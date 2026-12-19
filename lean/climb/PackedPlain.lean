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

theorem usize_add_one_toNat {a b : USize} (h : a < b) : (a + 1).toNat = a.toNat + 1 := by
  have hlt : a.toNat < b.toNat := USize.lt_iff_toNat_lt.mp h
  have hsz : b.toNat < 2 ^ System.Platform.numBits := b.toBitVec.isLt
  rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt (by omega)]

theorem usize_add_one_le {a b : USize} (h : a < b) : a + 1 ≤ b := by
  apply USize.le_iff_toNat_le.mpr
  rw [usize_add_one_toNat h]
  exact USize.lt_iff_toNat_lt.mp h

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
  hlen : len ≤ cap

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
    hcap := by rw [hcn]; exact hc.2
    hlen := USize.zero_le }

@[noinline] def growAndPush (bytes : ByteArray) (cap len : USize) (v : PackedState) : Option U64Buf :=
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
    some { bytes := bytes3, cap := cap2, len := len + 1,
           hsz := by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hsz2,
           hcap := hcap2,
           hlen := usize_add_one_le hlen2 }
  else none

inductive ExpandOut where
  | ok (j : USize) (batch : U64Buf) (viol : UInt64)
  | overflow

@[inline] def incViol (viol : UInt64) : UInt64 :=
  if viol == 0xFFFFFFFFFFFFFFFF then viol else viol + 1

/-- Stage 1: expand states into an L1-resident batch buffer completely branchlessly (even `blocked`
is branchless via conditional index advance `bLen + (1 - blockedBit)`). -/
def conflictP (n : UInt64) (s : PackedState) (i l k : UInt64) : Bool :=
  if h : k < n then
    if k != i && s.level k >= l then true
    else conflictP n s i l (k + 1)
  else false
termination_by n.toNat - k.toNat
decreasing_by
  have hlt : k.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hsz : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

def critCountP (n : UInt64) (s : PackedState) (k c : UInt64) : UInt64 :=
  if h : k < n then
    critCountP n s (k + 1) (if s.pc k == 3 then c + 1 else c)
  else c
termination_by n.toNat - k.toNat
decreasing_by
  have hlt : k.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp h
  have hsz : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  omega

def expandBatch
    (n pcMask : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (j : USize) (hj0 : j < fLen) (s : PackedState) (i : UInt64)
    (bBytes : ByteArray) (bCap bLimit bLen : USize)
    (hbSz : bCap.toNat * 8 ≤ bBytes.size) (hbCap : bCap.toNat * 8 ≤ 2 ^ 32)
    (hbLen : bLen ≤ bCap)
    (viol : UInt64) : ExpandOut :=
  if hi : i < n then
    if hb : bLen < bCap then
      let pc := s.pc i
      let l := s.level i
      let blocked := pc == 2 && conflictP n s i l 0 && s.victim n l == i
      let t : PackedState :=
        if pc == 0 then (s.setLevel i 1).setPc i 1
        else if pc == 1 then (s.setVictim n l i).setPc i 2
        else if pc == 2 then
          if l == n - 1 then s.setPc i 3 else (s.setLevel i (l + 1)).setPc i 1
        else (s.setLevel i 0).setPc i 0
      let bBytes' := bBytes.usetUInt64LE (bLen <<< 3) t.bits (bufOff hbSz hbCap hb)
      let bLen' := if blocked then bLen else bLen + 1
      expandBatch n pcMask fBytes fLen hfSz hfCap j hj0 s (i + 1) bBytes' bCap bLimit bLen'
        (by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hbSz) hbCap
        (by dsimp only [bLen']; split; exact hbLen; exact usize_add_one_le hb)
        viol
    else
      .overflow
  else
    let j' := j + 1
    if hj : j' < fLen then
      if bLen < bLimit then
        let s' : PackedState := ⟨fBytes.ugetUInt64LE (j' <<< 3) (bufOff hfSz hfCap hj)⟩
        let viol' := if critCountP n s' 0 0 > 1 then incViol viol else viol
        expandBatch n pcMask fBytes fLen hfSz hfCap j' hj s' 0 bBytes bCap bLimit bLen hbSz hbCap hbLen viol'
      else
        .ok j' { bytes := bBytes, cap := bCap, len := bLen, hsz := hbSz, hcap := hbCap, hlen := hbLen } viol
    else
      .ok j' { bytes := bBytes, cap := bCap, len := bLen, hsz := hbSz, hcap := hbCap, hlen := hbLen } viol
termination_by (fLen.toNat - j.toNat, n.toNat - i.toNat)
decreasing_by
  · apply Prod.Lex.right
    have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hi
    have hsz : n.toNat < 2 ^ 64 := n.toBitVec.isLt
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega
  · apply Prod.Lex.left
    have hlt0 : j.toNat < fLen.toNat := USize.lt_iff_toNat_lt.mp hj0
    change fLen.toNat - (j + 1).toNat < fLen.toNat - j.toNat
    rw [usize_add_one_toNat hj0]
    omega

theorem expandBatch_j_gt
    (n pcMask : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (j : USize) (hj0 : j < fLen) (s : PackedState) (i : UInt64)
    (bBytes : ByteArray) (bCap bLimit bLen : USize)
    (hbSz : bCap.toNat * 8 ≤ bBytes.size) (hbCap : bCap.toNat * 8 ≤ 2 ^ 32)
    (hbLen : bLen ≤ bCap) (viol : UInt64)
    (jOut : USize) (batchOut : U64Buf) (violOut : UInt64)
    (h : expandBatch n pcMask fBytes fLen hfSz hfCap j hj0 s i bBytes bCap bLimit bLen hbSz hbCap hbLen viol
           = .ok jOut batchOut violOut) :
    j.toNat < jOut.toNat := by
  suffices ∀ (m : Nat) (j : USize) (hj0 : j < fLen) (s : PackedState) (i : UInt64)
      (bBytes : ByteArray) (bLen : USize)
      (hbSz : bCap.toNat * 8 ≤ bBytes.size) (hbLen : bLen ≤ bCap) (viol : UInt64),
      (fLen.toNat - j.toNat) * (n.toNat + 1) + (n.toNat - i.toNat) = m →
      expandBatch n pcMask fBytes fLen hfSz hfCap j hj0 s i bBytes bCap bLimit bLen hbSz hbCap hbLen viol
        = .ok jOut batchOut violOut →
      j.toNat < jOut.toNat from
    this _ j hj0 s i bBytes bLen hbSz hbLen viol rfl h
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro j hj0 s i bBytes bLen hbSz hbLen viol hm h
    rw [expandBatch] at h
    split at h
    · rename_i hi
      split at h
      · have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hi
        have hsz : n.toNat < 2 ^ 64 := n.toBitVec.isLt
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        exact ih ((fLen.toNat - j.toNat) * (n.toNat + 1) + (n.toNat - (i + 1).toNat))
          (by omega) j hj0 s (i + 1) _ _ _ _ viol rfl h
      · cases h
    · have hlt0 : j.toNat < fLen.toNat := USize.lt_iff_toNat_lt.mp hj0
      have hj1 : (j + 1).toNat = j.toNat + 1 := usize_add_one_toNat hj0
      dsimp only at h
      split at h
      · rename_i hj'
        split at h
        · have hm' : (fLen.toNat - (j + 1).toNat) * (n.toNat + 1) + (n.toNat - (0 : UInt64).toNat) < m := by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            rw [hj1, h0, ← hm]
            have hsub : fLen.toNat - j.toNat = (fLen.toNat - (j.toNat + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            omega
          have hgt := ih _ hm' (j + 1) hj' _ 0 bBytes bLen hbSz hbLen _ rfl h
          omega
        · cases h; omega
      · cases h; omega

/-- Stage 1.5: 100% branchless pre-touch pass over the batch buffer so all initial probe cache lines
are pulled from SLC/L2 into L1D at full memory-level parallelism before `insertBatch`. -/
def prefetchBatch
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
termination_by bLen.toNat - m.toNat
decreasing_by
  have hlt : m.toNat < bLen.toNat := USize.lt_iff_toNat_lt.mp hm
  rw [usize_add_one_toNat hm]
  omega

inductive InsertOut where
  | ok (table : TF.PLoop.Tbl) (next : U64Buf)
  | full

/-- Stage 2: tight hash-table insertion loop over the L1-resident batch buffer, freeing all registers
and maximizing memory-level parallelism on `TF.PLoop.Tbl.insert`. -/
def insertBatch
    (bBytes : ByteArray) (bLen : USize)
    (hbSz : bLen.toNat * 8 ≤ bBytes.size) (hbCap : bLen.toNat * 8 ≤ 2 ^ 32)
    (m : USize)
    (tData : ByteArray) (tMask tCount : USize) (tHasSent : Bool)
    (htSz : (tMask.toNat + 1) * 8 ≤ tData.size) (htCap : (tMask.toNat + 1) * 8 ≤ 2 ^ 32)
    (nBytes : ByteArray) (nCap nLen : USize)
    (hnSz : nCap.toNat * 8 ≤ nBytes.size) (hnCap : nCap.toNat * 8 ≤ 2 ^ 32)
    (hnLen : nLen ≤ nCap) : InsertOut :=
  if hm : m < bLen then
    let t : PackedState := ⟨bBytes.ugetUInt64LE (m <<< 3) (bufOff hbSz hbCap hm)⟩
    let table : TF.PLoop.Tbl :=
      { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }
    match table.insert t with
    | some (⟨d', m', c', hs', hsz', hcap'⟩, false) =>
      insertBatch bBytes bLen hbSz hbCap (m + 1)
        d' m' c' hs' hsz' hcap'
        nBytes nCap nLen hnSz hnCap hnLen
    | some (⟨d', m', c', hs', hsz', hcap'⟩, true) =>
      if hn : nLen < nCap then
        let nBytes' := nBytes.usetUInt64LE (nLen <<< 3) t.bits (bufOff hnSz hnCap hn)
        insertBatch bBytes bLen hbSz hbCap (m + 1)
          d' m' c' hs' hsz' hcap'
          nBytes' nCap (nLen + 1)
          (by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hnSz) hnCap
          (usize_add_one_le hn)
      else
        match growAndPush nBytes nCap nLen t with
        | some g =>
          insertBatch bBytes bLen hbSz hbCap (m + 1)
            d' m' c' hs' hsz' hcap'
            g.bytes g.cap g.len g.hsz g.hcap g.hlen
        | none => .full
    | none => .full
  else
    .ok { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }
        { bytes := nBytes, cap := nCap, len := nLen, hsz := hnSz, hcap := hnCap, hlen := hnLen }
termination_by bLen.toNat - m.toNat
decreasing_by
  all_goals
    have hlt : m.toNat < bLen.toNat := USize.lt_iff_toNat_lt.mp hm
    rw [usize_add_one_toNat hm]
    omega

inductive LevelOut where
  | ok (table : TF.PLoop.Tbl) (next batch : U64Buf) (transitions viol acc : UInt64)
  | err

def levelBatched
    (n pcMask : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (j : USize) (bLimit : USize)
    (table : TF.PLoop.Tbl) (next batch : U64Buf)
    (transitions viol acc : UInt64) : LevelOut :=
  if hj : j < fLen then
    let s0 : PackedState := ⟨fBytes.ugetUInt64LE (j <<< 3) (bufOff hfSz hfCap hj)⟩
    let viol0 := if critCountP n s0 0 0 > 1 then incViol viol else viol
    let ⟨bBytes, bCap, _, hbSz, hbCap, _⟩ := batch
    match _heo : expandBatch n pcMask fBytes fLen hfSz hfCap j hj s0 0 bBytes bCap bLimit 0 hbSz hbCap USize.zero_le viol0 with
    | .overflow => .err
    | .ok j' batch1 viol1 =>
      have hbLeNat : batch1.len.toNat ≤ batch1.cap.toNat := USize.le_iff_toNat_le.mp batch1.hlen
      have hbSz1 : batch1.len.toNat * 8 ≤ batch1.bytes.size :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hbLeNat) batch1.hsz
      have hbCap1 : batch1.len.toNat * 8 ≤ 2 ^ 32 :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hbLeNat) batch1.hcap
      let ⟨nBytes, nCap, nLen, hnSz, hnCap, hnLen⟩ := next
      let ⟨tData, tMask, tCount, tHasSent, htSz, htCap⟩ := table
      let acc' := prefetchBatch batch1.bytes batch1.len hbSz1 hbCap1 tData tMask htSz htCap 0 acc
      match insertBatch batch1.bytes batch1.len hbSz1 hbCap1 0 tData tMask tCount tHasSent htSz htCap nBytes nCap nLen hnSz hnCap hnLen with
      | .full => .err
      | .ok table' next' =>
        levelBatched n pcMask fBytes fLen hfSz hfCap j' bLimit table' next' batch1
          (transitions + batch1.len.toUInt64) viol1 acc'
  else
    .ok table next batch transitions viol acc
termination_by fLen.toNat - j.toNat
decreasing_by
  have hlt : j.toNat < fLen.toNat := USize.lt_iff_toNat_lt.mp hj
  have hgt : j.toNat < j'.toNat := expandBatch_j_gt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _heo
  omega

structure PlainResult where
  table : TF.PLoop.Tbl
  count : UInt64
  transitions : UInt64
  violations : UInt64
  acc : UInt64

def bfs (n pcMask : UInt64) (bLimit : USize) : Nat → U64Buf → U64Buf → U64Buf →
    TF.PLoop.Tbl → UInt64 → UInt64 → UInt64 → UInt64 → Option PlainResult
  | 0, front, _, _, table, count, transitions, viol, acc =>
    if (0 : USize) < front.len then none
    else some { table, count, transitions, violations := viol, acc }
  | fuel + 1, front, next, batch, table, count, transitions, viol, acc =>
    if (0 : USize) < front.len then
      have hfLeNat : front.len.toNat ≤ front.cap.toNat := USize.le_iff_toNat_le.mp front.hlen
      have hfSz : front.len.toNat * 8 ≤ front.bytes.size :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hfLeNat) front.hsz
      have hfCap : front.len.toNat * 8 ≤ 2 ^ 32 :=
        Nat.le_trans (Nat.mul_le_mul_right 8 hfLeNat) front.hcap
      match levelBatched n pcMask front.bytes front.len hfSz hfCap 0 bLimit
          table { next with len := 0, hlen := USize.zero_le } batch transitions viol acc with
      | .err => none
      | .ok table' next' batch' transitions' viol' acc' =>
        bfs n pcMask bLimit fuel next' { front with len := 0, hlen := USize.zero_le } batch' table'
          (count + next'.len.toUInt64) transitions' viol' acc'
    else
      some { table, count, transitions, violations := viol, acc }

def mkPcMask (n : Nat) : UInt64 :=
  go n 0 0
where
  go : Nat → UInt64 → UInt64 → UInt64
    | 0, _, acc => acc
    | k + 1, sh, acc => go k (sh + 5) (acc ||| (1 <<< sh))

def runPackedPlain (nNat capBits fuel : Nat) : Option PlainResult :=
  let n := nNat.toUInt64
  let pcMask := mkPcMask nNat
  let cap := 1 <<< capBits
  let init : PackedState := ⟨0⟩
  match (TF.PLoop.Tbl.empty 8 cap).insert init with
  | none => none
  | some (table, _) =>
    let f0 := mkBuf 8192
    if h : (0 : USize) < f0.cap then
      let f1 : U64Buf :=
        { f0 with
          bytes := f0.bytes.usetUInt64LE ((0 : USize) <<< 3) init.bits (bufOff f0.hsz f0.hcap h),
          len := 1,
          hsz := by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact f0.hsz,
          hlen := by simpa using usize_add_one_le h }
      let n0 := mkBuf 8192
      let bCapNat := max 256 (nNat * 4 + 16)
      let b0 := mkBuf bCapNat
      let bLimit : USize := USize.ofNat (bCapNat - nNat - 1)
      bfs n pcMask bLimit fuel f1 n0 b0 table 1 0 0 0
    else none

def levelUnbatched
    (n : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (j : USize) (hj0 : j < fLen) (s : PackedState) (i : UInt64)
    (tData : ByteArray) (tMask tCount : USize) (tHasSent : Bool)
    (htSz : (tMask.toNat + 1) * 8 ≤ tData.size) (htCap : (tMask.toNat + 1) * 8 ≤ 2 ^ 32)
    (nBytes : ByteArray) (nCap nLen : USize)
    (hnSz : nCap.toNat * 8 ≤ nBytes.size) (hnCap : nCap.toNat * 8 ≤ 2 ^ 32)
    (hnLen : nLen ≤ nCap)
    (batch : U64Buf) (transitions viol : UInt64) : LevelOut :=
  if hi : i < n then
    let pc := s.pc i
    let l := s.level i
    let blocked := pc == 2 && conflictP n s i l 0 && s.victim n l == i
    let t : PackedState :=
      if pc == 0 then (s.setLevel i 1).setPc i 1
      else if pc == 1 then (s.setVictim n l i).setPc i 2
      else if pc == 2 then
        if l == n - 1 then s.setPc i 3 else (s.setLevel i (l + 1)).setPc i 1
      else (s.setLevel i 0).setPc i 0
    if blocked then
      levelUnbatched n fBytes fLen hfSz hfCap j hj0 s (i + 1)
        tData tMask tCount tHasSent htSz htCap
        nBytes nCap nLen hnSz hnCap hnLen batch transitions viol
    else
      let table : TF.PLoop.Tbl :=
        { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }
      match table.insert t with
      | some (⟨d', m', c', hs', hsz', hcap'⟩, false) =>
        levelUnbatched n fBytes fLen hfSz hfCap j hj0 s (i + 1)
          d' m' c' hs' hsz' hcap'
          nBytes nCap nLen hnSz hnCap hnLen batch (transitions + 1) viol
      | some (⟨d', m', c', hs', hsz', hcap'⟩, true) =>
        if hn : nLen < nCap then
          let nBytes' := nBytes.usetUInt64LE (nLen <<< 3) t.bits (bufOff hnSz hnCap hn)
          levelUnbatched n fBytes fLen hfSz hfCap j hj0 s (i + 1)
            d' m' c' hs' hsz' hcap'
            nBytes' nCap (nLen + 1)
            (by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hnSz) hnCap
            (usize_add_one_le hn) batch (transitions + 1) viol
        else
          match growAndPush nBytes nCap nLen t with
          | some g =>
            levelUnbatched n fBytes fLen hfSz hfCap j hj0 s (i + 1)
              d' m' c' hs' hsz' hcap'
              g.bytes g.cap g.len g.hsz g.hcap g.hlen batch (transitions + 1) viol
          | none => .err
      | none => .err
  else
    let j' := j + 1
    if hj : j' < fLen then
      let s' : PackedState := ⟨fBytes.ugetUInt64LE (j' <<< 3) (bufOff hfSz hfCap hj)⟩
      let viol' := if critCountP n s' 0 0 > 1 then incViol viol else viol
      levelUnbatched n fBytes fLen hfSz hfCap j' hj s' 0
        tData tMask tCount tHasSent htSz htCap
        nBytes nCap nLen hnSz hnCap hnLen batch transitions viol'
    else
      .ok { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }
          { bytes := nBytes, cap := nCap, len := nLen, hsz := hnSz, hcap := hnCap, hlen := hnLen }
          batch transitions viol 0
termination_by (fLen.toNat - j.toNat, n.toNat - i.toNat)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right
       have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hi
       have hsz : n.toNat < 2 ^ 64 := n.toBitVec.isLt
       rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
       omega)
    | (apply Prod.Lex.left
       have hlt0 : j.toNat < fLen.toNat := USize.lt_iff_toNat_lt.mp hj0
       change fLen.toNat - (j + 1).toNat < fLen.toNat - j.toNat
       rw [usize_add_one_toNat hj0]
       omega)

def bfsUnbatched (n : UInt64) : Nat → U64Buf → U64Buf → U64Buf →
    TF.PLoop.Tbl → UInt64 → UInt64 → UInt64 → Option PlainResult
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, front, next, batch, table, count, transitions, viol =>
    have hfLeNat : front.len.toNat ≤ front.cap.toNat := USize.le_iff_toNat_le.mp front.hlen
    have hfSz : front.len.toNat * 8 ≤ front.bytes.size :=
      Nat.le_trans (Nat.mul_le_mul_right 8 hfLeNat) front.hsz
    have hfCap : front.len.toNat * 8 ≤ 2 ^ 32 :=
      Nat.le_trans (Nat.mul_le_mul_right 8 hfLeNat) front.hcap
    if h : (0 : USize) < front.len then
      let s0 : PackedState := ⟨front.bytes.ugetUInt64LE ((0 : USize) <<< 3) (bufOff hfSz hfCap h)⟩
      let viol0 := if critCountP n s0 0 0 > 1 then incViol viol else viol
      let ⟨tData, tMask, tCount, tHasSent, htSz, htCap⟩ := table
      let ⟨nBytes, nCap, _, hnSz, hnCap, _⟩ := next
      match levelUnbatched n front.bytes front.len hfSz hfCap 0 h s0 0
          tData tMask tCount tHasSent htSz htCap
          nBytes nCap 0 hnSz hnCap USize.zero_le batch transitions viol0 with
      | .err => none
      | .ok table' next' batch' transitions' viol' _ =>
        bfsUnbatched n fuel next' { front with len := 0, hlen := USize.zero_le } batch' table'
          (count + next'.len.toUInt64) transitions' viol'
    else
      some { table, count, transitions, violations := viol, acc := 0 }

def runPackedPlainUnbatched (nNat capBits fuel : Nat) : Option PlainResult :=
  let init : PackedState := ⟨0⟩
  match (TF.PLoop.Tbl.empty 8 (1 <<< capBits)).insert init with
  | none => none
  | some (table, _) =>
    match growAndPush (mkBuf 8192).bytes 8192 0 init with
    | some f1 => bfsUnbatched nNat.toUInt64 fuel f1 (mkBuf 8192) (mkBuf 1) table 1 0 0
    | none => none

def main (args : List String) : IO Unit := do
  let nNat := (args.headD "5").toNat!
  let n := nNat.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let t0 ← Counters.start
  let run := if args.getD 2 "" == "unbatched" then runPackedPlainUnbatched else runPackedPlain
  match run nNat capBits (1 <<< 30) with
  | none =>
    IO.println "overflow or fuel exhausted"
  | some res =>
    let count := res.count
    let transitions := res.transitions
    let viol := res.violations
    let acc := res.acc
    let t1 ← Counters.stop
    let dt := (t1 - t0).toFloat / 1e9
    if count == 0 && acc == 1 then IO.println ""
    IO.println s!"n={n} states={count} transitions={transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / count.toFloat}"
