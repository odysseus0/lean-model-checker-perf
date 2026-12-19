import Counters
import PackedLoop

@[inline] def PackedState.pc (s : PackedState) (i : UInt64) : UInt64 := (s.bits >>> (5 * i)) &&& 3
@[inline] def PackedState.level (s : PackedState) (i : UInt64) : UInt64 := (s.bits >>> (5 * i + 2)) &&& 7
@[inline] def PackedState.victim (s : PackedState) (n l : UInt64) : UInt64 := (s.bits >>> (5 * n + 3 * (l - 1))) &&& 7
@[inline] def PackedState.setPc (s : PackedState) (i v : UInt64) : PackedState :=
  ⟨(s.bits &&& ~~~(3 <<< (5 * i))) ||| (v <<< (5 * i))⟩
@[inline] def PackedState.setLevel (s : PackedState) (i v : UInt64) : PackedState :=
  ⟨(s.bits &&& ~~~(7 <<< (5 * i + 2))) ||| (v <<< (5 * i + 2))⟩
@[inline] def PackedState.setVictim (s : PackedState) (n l v : UInt64) : PackedState :=
  let sh := 5 * n + 3 * (l - 1)
  ⟨(s.bits &&& ~~~(7 <<< sh)) ||| (v <<< sh)⟩

/-! The sharded parallel checker on climb 2's table: each task owns one shard's
proved `TF.PLoop.Tbl` (all-ones empty slots), absorbs its incoming states in
blocks of 256 after a read-ahead pass over their first probe slots, and expands
its new states branchlessly into an L1-sized batch that it then routes to the
shards. The stages up to `insertBatch` are PackedProved.lean's, copied: that
file is climb 2's frozen snapshot and defines its own `main`. -/

theorem bufOff {b : ByteArray} {cap j : USize}
    (hsz : cap.toNat * 8 ≤ b.size) (hcap : cap.toNat * 8 ≤ 2 ^ 32) (hj : j < cap) :
    (j <<< 3).toNat + 8 ≤ b.size := by
  have hj' : j.toNat < cap.toNat := USize.lt_iff_toNat_lt.mp hj
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  rw [Lean.Runtime.Big.BigNat.shiftLeft_toNat _ (by omega)]
  omega

theorem maskOff {b : ByteArray} {mask x : USize}
    (hsz : (mask.toNat + 1) * 8 ≤ b.size) (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32) :
    ((x &&& mask) <<< 3).toNat + 8 ≤ b.size := by
  have h1 := TF.PLoop.and_le x mask
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  rw [Lean.Runtime.Big.BigNat.shiftLeft_toNat _ (by omega)]
  omega

structure U64Buf where
  bytes : ByteArray
  cap : USize
  len : USize
  hsz : cap.toNat * 8 ≤ bytes.size
  hcap : cap.toNat * 8 ≤ 2 ^ 32

instance : Inhabited U64Buf :=
  ⟨{ bytes := TF.PLoop.zeros 8, cap := 1, len := 0,
     hsz := by rw [TF.PLoop.zeros_size]; simp,
     hcap := by simp }⟩

def mkBuf (capNat : Nat) : U64Buf :=
  let c := if 0 < capNat ∧ capNat * 8 ≤ 2 ^ 32 then capNat else 1
  have hc : 0 < c ∧ c * 8 ≤ 2 ^ 32 := by dsimp [c]; split <;> first | assumption | omega
  have hlt : c < USize.size := by have := USize.le_size; omega
  let cap : USize := USize.ofNat c
  have hcn : cap.toNat = c := USize.toNat_ofNat_of_lt' hlt
  { bytes := TF.PLoop.zeros (c * 8)
    cap
    len := 0
    hsz := by rw [TF.PLoop.zeros_size, hcn]; exact Nat.le_refl _
    hcap := by rw [hcn]; exact hc.2 }

@[noinline] def growAndPush (bytes : ByteArray) (cap len : USize) (v : PackedState) : U64Buf :=
  let bytes2 := bytes ++ bytes
  let newCapNat := if cap.toNat == 0 then 1 else cap.toNat * 2
  if h : newCapNat * 8 ≤ bytes2.size ∧ newCapNat * 8 ≤ 2 ^ 32 ∧ len.toNat < newCapNat then
    have hlt : newCapNat < USize.size := by have := USize.le_size; omega
    let cap2 : USize := USize.ofNat newCapNat
    have hcap2Nat : cap2.toNat = newCapNat := USize.toNat_ofNat_of_lt' hlt
    have hsz2 : cap2.toNat * 8 ≤ bytes2.size := by rw [hcap2Nat]; exact h.1
    have hcap2 : cap2.toNat * 8 ≤ 2 ^ 32 := by rw [hcap2Nat]; exact h.2.1
    have hlen2 : len < cap2 := USize.lt_iff_toNat_lt.mpr (by rw [hcap2Nat]; exact h.2.2)
    let bytes3 := bytes2.usetUInt64LE (len <<< 3) v.bits (bufOff hsz2 hcap2 hlen2)
    { bytes := bytes3, cap := cap2, len := len + 1,
      hsz := by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hsz2,
      hcap := hcap2 }
  else panic! "frontier overflow"

structure ExpandOut where
  j : USize
  batch : U64Buf
  viol : UInt64
  deriving Inhabited

/-- Stage 1: expand states into an L1-resident batch buffer completely branchlessly (even `blocked`
is branchless via conditional index advance `bLen + (1 - blockedBit)`). -/
partial def expandBatch
    (n pcMask : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (j : USize) (s : PackedState) (i : UInt64)
    (bBytes : ByteArray) (bCap bLimit bLen : USize)
    (hbSz : bCap.toNat * 8 ≤ bBytes.size) (hbCap : bCap.toNat * 8 ≤ 2 ^ 32)
    (viol : UInt64) : ExpandOut :=
  if i == n then
    let j' := j + 1
    if hj : j' < fLen then
      if bLen < bLimit then
        let s' : PackedState := ⟨fBytes.ugetUInt64LE (j' <<< 3) (bufOff hfSz hfCap hj)⟩
        let m := s'.bits &&& (s'.bits >>> 1) &&& pcMask
        let viol' := if (m &&& (m - 1)) != 0 then viol + 1 else viol
        expandBatch n pcMask fBytes fLen hfSz hfCap j' s' 0 bBytes bCap bLimit bLen hbSz hbCap viol'
      else
        { j := j', batch := { bytes := bBytes, cap := bCap, len := bLen, hsz := hbSz, hcap := hbCap }, viol }
    else
      { j := j', batch := { bytes := bBytes, cap := bCap, len := bLen, hsz := hbSz, hcap := hbCap }, viol }
  else
    if hb : bLen < bCap then
      let sh := 5 * i
      let pc := s.pc i
      let l := s.level i
      let vsh := 5 * n + 3 * (l - 1)
      let vic := s.victim n l
      let lvlMask := pcMask * 7
      let others := ((s.bits >>> 2) &&& lvlMask) &&& ~~~(7 <<< sh)
      let conflBits := (others + pcMask * ((8 : UInt64) - l)) &&& (pcMask <<< 3)
      let notPc2OrVic := (pc ^^^ 2) ||| (vic ^^^ i)
      let blockedBit := ((notPc2OrVic - 1) &&& ((0 : UInt64) - conflBits)) >>> 63
      let tClear := s.bits &&& ~~~(31 <<< sh)
      let tInc := tClear ||| ((((l + 1) <<< 2) ||| 1) <<< sh)
      let t1 := ((s.bits &&& ~~~(7 <<< vsh)) ||| (i <<< vsh)) ^^^ (3 <<< sh)
      let t2 := if l == n - 1 then s.bits ||| (3 <<< sh) else tInc
      let t03 := if pc == 0 then tInc else tClear
      let t12 := if pc == 1 then t1 else t2
      let t : PackedState := ⟨if ((pc ^^^ (pc >>> 1)) &&& 1) == 0 then t03 else t12⟩
      let bBytes' := bBytes.usetUInt64LE (bLen <<< 3) t.bits (bufOff hbSz hbCap hb)
      let bLen' := bLen + (1 - blockedBit).toUSize
      expandBatch n pcMask fBytes fLen hfSz hfCap j s (i + 1) bBytes' bCap bLimit bLen'
        (by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hbSz) hbCap viol
    else
      panic! "batch overflow"

/-- Stage 1.5: 100% branchless pre-touch pass over the batch buffer so all initial probe cache lines
are pulled from SLC/L2 into L1D at full memory-level parallelism before `insertBatch`. -/
partial def prefetchBatch
    (bBytes : ByteArray) (bLen : USize)
    (hbSz : bLen.toNat * 8 ≤ bBytes.size) (hbCap : bLen.toNat * 8 ≤ 2 ^ 32)
    (tData : ByteArray) (tMask : USize)
    (htSz : (tMask.toNat + 1) * 8 ≤ tData.size) (htCap : (tMask.toNat + 1) * 8 ≤ 2 ^ 32)
    (m : USize) (acc : UInt64) : UInt64 :=
  if hm : m < bLen then
    let t : PackedState := ⟨bBytes.ugetUInt64LE (m <<< 3) (bufOff hbSz hbCap hm)⟩
    let x := (TF.PLoop.PRec.hash t).toUSize
    let v := tData.ugetUInt64LE ((x &&& tMask) <<< 3) (maskOff htSz htCap)
    prefetchBatch bBytes bLen hbSz hbCap tData tMask htSz htCap (m + 1) (acc ^^^ v)
  else acc

structure InsertOut where
  table : TF.PLoop.Tbl
  next : U64Buf
  deriving Inhabited

/-- Stage 2: tight hash-table insertion loop over the L1-resident batch buffer, freeing all registers
and maximizing memory-level parallelism on `TF.PLoop.Tbl.insert`. -/
partial def insertBatch
    (bBytes : ByteArray) (bLen : USize)
    (hbSz : bLen.toNat * 8 ≤ bBytes.size) (hbCap : bLen.toNat * 8 ≤ 2 ^ 32)
    (m : USize)
    (tData : ByteArray) (tMask tCount : USize) (tHasSent : Bool)
    (htSz : (tMask.toNat + 1) * 8 ≤ tData.size) (htCap : (tMask.toNat + 1) * 8 ≤ 2 ^ 32)
    (nBytes : ByteArray) (nCap nLen : USize)
    (hnSz : nCap.toNat * 8 ≤ nBytes.size) (hnCap : nCap.toNat * 8 ≤ 2 ^ 32) : InsertOut :=
  if hm : m < bLen then
    let t : PackedState := ⟨bBytes.ugetUInt64LE (m <<< 3) (bufOff hbSz hbCap hm)⟩
    let table : TF.PLoop.Tbl :=
      { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }
    match table.insert t with
    | some (⟨d', m', c', hs', hsz', hcap'⟩, false) =>
      insertBatch bBytes bLen hbSz hbCap (m + 1)
        d' m' c' hs' hsz' hcap'
        nBytes nCap nLen hnSz hnCap
    | some (⟨d', m', c', hs', hsz', hcap'⟩, true) =>
      if hn : nLen < nCap then
        let nBytes' := nBytes.usetUInt64LE (nLen <<< 3) t.bits (bufOff hnSz hnCap hn)
        insertBatch bBytes bLen hbSz hbCap (m + 1)
          d' m' c' hs' hsz' hcap'
          nBytes' nCap (nLen + 1)
          (by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hnSz) hnCap
      else
        let g := growAndPush nBytes nCap nLen t
        insertBatch bBytes bLen hbSz hbCap (m + 1)
          d' m' c' hs' hsz' hcap'
          g.bytes g.cap g.len g.hsz g.hcap
    | none => panic! "table full"
  else
    { table := { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap },
      next := { bytes := nBytes, cap := nCap, len := nLen, hsz := hnSz, hcap := hnCap } }

def mkPcMask (n : Nat) : UInt64 :=
  go n 0 0
where
  go : Nat → UInt64 → UInt64 → UInt64
    | 0, _, acc => acc
    | k + 1, sh, acc => go k (sh + 5) (acc ||| (1 <<< sh))


@[inline] def shardOf (k : Nat) (t : PackedState) : Nat := ((TF.PLoop.PRec.hash t >>> 40).toNat) % k

@[inline] def push (b : U64Buf) (v : PackedState) : U64Buf :=
  let ⟨bytes, cap, len, hsz, hcap⟩ := b
  if h : len < cap then
    { bytes := bytes.usetUInt64LE (len <<< 3) v.bits (bufOff hsz hcap h), cap, len := len + 1,
      hsz := by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hsz, hcap }
  else growAndPush bytes cap len v

/-- Insert a buffer's states into the shard's table in blocks of 256, each block after a
read-ahead pass over its first probe slots; the new states go to `fresh`. -/
partial def absorbBlocks
    (bBytes : ByteArray) (bLen : USize)
    (hbSz : bLen.toNat * 8 ≤ bBytes.size) (hbCap : bLen.toNat * 8 ≤ 2 ^ 32)
    (start : USize) (table : TF.PLoop.Tbl) (fresh : U64Buf) (acc : UInt64) :
    TF.PLoop.Tbl × U64Buf × UInt64 :=
  if start < bLen then
    let stop := if bLen - start < 256 then bLen else start + 256
    if hs : stop ≤ bLen then
      have hle : stop.toNat ≤ bLen.toNat := USize.le_iff_toNat_le.mp hs
      have hsz' : stop.toNat * 8 ≤ bBytes.size := Nat.le_trans (Nat.mul_le_mul_right 8 hle) hbSz
      have hcap' : stop.toNat * 8 ≤ 2 ^ 32 := Nat.le_trans (Nat.mul_le_mul_right 8 hle) hbCap
      let ⟨tData, tMask, tCount, tHasSent, htSz, htCap⟩ := table
      let acc' := prefetchBatch bBytes stop hsz' hcap' tData tMask htSz htCap start acc
      let ⟨nBytes, nCap, nLen, hnSz, hnCap⟩ := fresh
      let io := insertBatch bBytes stop hsz' hcap' start tData tMask tCount tHasSent htSz htCap
        nBytes nCap nLen hnSz hnCap
      absorbBlocks bBytes bLen hbSz hbCap stop io.table io.next acc'
    else panic! "bad block"
  else (table, fresh, acc)

def absorb (buf : U64Buf) (table : TF.PLoop.Tbl) (fresh : U64Buf) (acc : UInt64) :
    TF.PLoop.Tbl × U64Buf × UInt64 :=
  if hle : buf.len ≤ buf.cap then
    have h : buf.len.toNat ≤ buf.cap.toNat := USize.le_iff_toNat_le.mp hle
    absorbBlocks buf.bytes buf.len (Nat.le_trans (Nat.mul_le_mul_right 8 h) buf.hsz)
      (Nat.le_trans (Nat.mul_le_mul_right 8 h) buf.hcap) 0 table fresh acc
  else panic! "bad buffer"

/-- Route a batch's successors to the shards' outgoing buffers. -/
partial def scatter (k : Nat) (bBytes : ByteArray) (bLen : USize)
    (hbSz : bLen.toNat * 8 ≤ bBytes.size) (hbCap : bLen.toNat * 8 ≤ 2 ^ 32)
    (m : USize) (outs : Array U64Buf) : Array U64Buf :=
  if hm : m < bLen then
    let t : PackedState := ⟨bBytes.ugetUInt64LE (m <<< 3) (bufOff hbSz hbCap hm)⟩
    scatter k bBytes bLen hbSz hbCap (m + 1) (outs.modify (shardOf k t) (push · t))
  else outs

structure Route where
  outs : Array U64Buf
  batch : U64Buf
  transitions : UInt64
  viol : UInt64
  deriving Inhabited

/-- Expand the shard's new states batch by batch (climb 2's branchless stage 1) and route
each batch's successors. -/
partial def expandRoute (k : Nat) (n pcMask : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (j : USize) (bLimit : USize) (r : Route) : Route :=
  if hj : j < fLen then
    let ⟨outs, ⟨bBytes, bCap, _, hbSz, hbCap⟩, tr, viol⟩ := r
    let s0 : PackedState := ⟨fBytes.ugetUInt64LE (j <<< 3) (bufOff hfSz hfCap hj)⟩
    let m := s0.bits &&& (s0.bits >>> 1) &&& pcMask
    let viol0 := if (m &&& (m - 1)) != 0 then viol + 1 else viol
    let eo := expandBatch n pcMask fBytes fLen hfSz hfCap j s0 0 bBytes bCap bLimit 0 hbSz hbCap viol0
    let b := eo.batch
    if hle : b.len ≤ b.cap then
      have h : b.len.toNat ≤ b.cap.toNat := USize.le_iff_toNat_le.mp hle
      let outs := scatter k b.bytes b.len (Nat.le_trans (Nat.mul_le_mul_right 8 h) b.hsz)
        (Nat.le_trans (Nat.mul_le_mul_right 8 h) b.hcap) 0 outs
      expandRoute k n pcMask fBytes fLen hfSz hfCap eo.j bLimit
        ⟨outs, b, tr + b.len.toUInt64, eo.viol⟩
    else panic! "bad batch"
  else r

def expandAll (k : Nat) (n pcMask : UInt64) (bLimit : USize) (fresh batch : U64Buf) : Route :=
  let outs := (Array.range k).map fun _ => mkBuf 1024
  if hle : fresh.len ≤ fresh.cap then
    have h : fresh.len.toNat ≤ fresh.cap.toNat := USize.le_iff_toNat_le.mp hle
    expandRoute k n pcMask fresh.bytes fresh.len (Nat.le_trans (Nat.mul_le_mul_right 8 h) fresh.hsz)
      (Nat.le_trans (Nat.mul_le_mul_right 8 h) fresh.hcap) 0 bLimit ⟨outs, batch, 0, 0⟩
  else panic! "bad frontier"

structure Report where
  outs : Array U64Buf
  transitions : UInt64
  viol : UInt64
  fresh : UInt64
  acc : UInt64
  deriving Inhabited

partial def workerLoop (k : Nat) (n pcMask : UInt64) (bLimit : USize)
    (inbox : Std.Channel.Sync (Option (Array U64Buf))) (outbox : Std.Channel.Sync Report)
    (table : TF.PLoop.Tbl) (fresh batch : U64Buf) (acc : UInt64) : BaseIO Unit := do
  match ← inbox.recv with
  | none => pure ()
  | some incoming =>
    let mut st := (table, { fresh with len := 0 }, acc)
    for buf in incoming do
      st := absorb buf st.1 st.2.1 st.2.2
    let (table, fresh, acc) := st
    let r := expandAll k n pcMask bLimit fresh batch
    outbox.send ⟨r.outs, r.transitions, r.viol, fresh.len.toUInt64, acc⟩
    workerLoop k n pcMask bLimit inbox outbox table fresh r.batch acc

def main (args : List String) : IO Unit := do
  let nNat := (args.headD "5").toNat!
  let n := nNat.toUInt64
  let pcMask := mkPcMask nNat
  let capBits := (args.getD 1 "22").toNat!
  let k := (args.getD 2 "1").toNat!
  let t0 ← Counters.start
  let shardCap := (1 <<< capBits) / k
  let bCapNat := max 256 (nNat * 4 + 16)
  let bLimit : USize := USize.ofNat (bCapNat - nNat - 1)
  let inboxes ← (Array.range k).mapM fun _ =>
    (Std.Channel.Sync.new : BaseIO (Std.Channel.Sync (Option (Array U64Buf))))
  let outboxes ← (Array.range k).mapM fun _ => (Std.Channel.Sync.new : BaseIO (Std.Channel.Sync Report))
  let mut workers := #[]
  for (inbox, outbox) in inboxes.zip outboxes do
    let t ← IO.asTask (prio := .dedicated) do
      workerLoop k n pcMask bLimit inbox outbox (TF.PLoop.Tbl.empty 8 shardCap) (mkBuf 8192)
        (mkBuf bCapNat) 0
    workers := workers.push t
  let init : PackedState := ⟨0⟩
  let j0 := shardOf k init
  for (inbox, j) in inboxes.zipIdx do
    inbox.send (some (if j == j0 then #[push (mkBuf 8) init] else #[]))
  let mut count : UInt64 := 0
  let mut transitions : UInt64 := 0
  let mut viol : UInt64 := 0
  let mut acc : UInt64 := 0
  repeat
    let mut reports : Array Report := #[]
    for outbox in outboxes do
      reports := reports.push (← outbox.recv)
    for r in reports do
      count := count + r.fresh
      transitions := transitions + r.transitions
      viol := viol + r.viol
      acc := acc ^^^ r.acc
    let pending := reports.foldl (fun s r => s + r.outs.foldl (fun s b => s + b.len.toNat) 0) 0
    if pending == 0 then break
    for (inbox, j) in inboxes.zipIdx do
      inbox.send (some (reports.map (·.outs[j]!)))
  for inbox in inboxes do
    inbox.send none
  for t in workers do
    let _ ← IO.wait t
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  if count == 0 && acc == 1 then IO.println ""
  IO.println s!"n={n} states={count} transitions={transitions} violations={viol} k={k} mode=climb time={dt}s ns_per_state={dt * 1e9 / count.toFloat}"
