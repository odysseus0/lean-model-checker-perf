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

structure LevelOut where
  table : TF.PLoop.Tbl
  next : U64Buf
  batch : U64Buf
  transitions : UInt64
  viol : UInt64
  acc : UInt64
  deriving Inhabited

partial def levelBatched
    (n pcMask : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (j : USize) (bLimit : USize)
    (table : TF.PLoop.Tbl) (next batch : U64Buf)
    (transitions viol acc : UInt64) : LevelOut :=
  if hj : j < fLen then
    let s0 : PackedState := ⟨fBytes.ugetUInt64LE (j <<< 3) (bufOff hfSz hfCap hj)⟩
    let m := s0.bits &&& (s0.bits >>> 1) &&& pcMask
    let viol0 := if (m &&& (m - 1)) != 0 then viol + 1 else viol
    let ⟨bBytes, bCap, _, hbSz, hbCap⟩ := batch
    let eo := expandBatch n pcMask fBytes fLen hfSz hfCap j s0 0 bBytes bCap bLimit 0 hbSz hbCap viol0
    let batch1 := eo.batch
    if hle : batch1.len ≤ batch1.cap then
      have hbLeNat : batch1.len.toNat ≤ batch1.cap.toNat := USize.le_iff_toNat_le.mp hle
      have hbSz1 : batch1.len.toNat * 8 ≤ batch1.bytes.size :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hbLeNat) batch1.hsz
      have hbCap1 : batch1.len.toNat * 8 ≤ 2 ^ 32 :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hbLeNat) batch1.hcap
      let ⟨nBytes, nCap, nLen, hnSz, hnCap⟩ := next
      let ⟨tData, tMask, tCount, tHasSent, htSz, htCap⟩ := table
      let acc' := prefetchBatch batch1.bytes batch1.len hbSz1 hbCap1 tData tMask htSz htCap 0 acc
      let io := insertBatch batch1.bytes batch1.len hbSz1 hbCap1 0 tData tMask tCount tHasSent htSz htCap nBytes nCap nLen hnSz hnCap
      levelBatched n pcMask fBytes fLen hfSz hfCap eo.j bLimit io.table io.next batch1
        (transitions + batch1.len.toUInt64) eo.viol acc'
    else panic! "bad batch"
  else
    { table, next, batch, transitions, viol, acc }

partial def bfs (n pcMask : UInt64) (bLimit : USize) (front next batch : U64Buf)
    (table : TF.PLoop.Tbl) (count transitions viol acc : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  if (0 : USize) < front.len then
    if hle : front.len ≤ front.cap then
      have hfLeNat : front.len.toNat ≤ front.cap.toNat := USize.le_iff_toNat_le.mp hle
      have hfSz : front.len.toNat * 8 ≤ front.bytes.size :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hfLeNat) front.hsz
      have hfCap : front.len.toNat * 8 ≤ 2 ^ 32 :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hfLeNat) front.hcap
      let out := levelBatched n pcMask front.bytes front.len hfSz hfCap 0 bLimit
        table { next with len := 0 } batch transitions viol acc
      bfs n pcMask bLimit out.next { front with len := 0 } out.batch out.table
        (count + out.next.len.toUInt64) out.transitions out.viol out.acc
    else panic! "bad frontier"
  else (count, transitions, viol, acc)

def mkPcMask (n : Nat) : UInt64 :=
  go n 0 0
where
  go : Nat → UInt64 → UInt64 → UInt64
    | 0, _, acc => acc
    | k + 1, sh, acc => go k (sh + 5) (acc ||| (1 <<< sh))

def main (args : List String) : IO Unit := do
  let nNat := (args.headD "5").toNat!
  let n := nNat.toUInt64
  let pcMask := mkPcMask nNat
  let capBits := (args.getD 1 "26").toNat!
  let cap := 1 <<< capBits
  let t0 ← Counters.start
  let init : PackedState := ⟨0⟩
  let table := (TF.PLoop.Tbl.empty 8 cap).insert init |>.get!.1
  let f0 := mkBuf 8192
  let f1 :=
    if h : (0 : USize) < f0.cap then
      { f0 with
        bytes := f0.bytes.usetUInt64LE ((0 : USize) <<< 3) init.bits (bufOff f0.hsz f0.hcap h),
        len := 1,
        hsz := by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact f0.hsz }
    else f0
  let n0 := mkBuf 8192
  let bCapNat := max 256 (nNat * 4 + 16)
  let b0 := mkBuf bCapNat
  let bLimit : USize := USize.ofNat (bCapNat - nNat - 1)
  let (count, transitions, viol, acc) := bfs n pcMask bLimit f1 n0 b0 table 1 0 0 0
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  if count == 0 && acc == 1 then IO.println ""
  IO.println s!"n={n} states={count} transitions={transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / count.toFloat}"
