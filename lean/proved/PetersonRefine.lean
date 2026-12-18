import PackedLoopTable

/-! # Refinement proof: packed Peterson filter lock refines the plain model

This module connects the plain Peterson filter lock semantics (faithful to `lean/Natural.lean`)
to the totalized field-by-field packed `UInt64` (and `PackedState`) step from `PackedProved.lean`,
constructs `TF.PLoopProof.Impl`, and instantiates `TF.PLoopProof.runW_sound` and
`TF.PLoopProof.run_sound` with `TF.PLoop.tblVSet` (and `TF.PLoop.shardVSet`).

Bit layout for `N` processes (`N ≠ 1 ∧ N ≤ 8`, so `5 * N + 3 * (N - 1) ≤ 61 < 64`):
- `pc[i]`     (`0 ≤ i < N`):         2 bits at `[5 * i, 5 * i + 2)`
- `level[i]`  (`0 ≤ i < N`):         3 bits at `[5 * i + 2, 5 * i + 5)`
- `victim[l]` (`1 ≤ l ≤ N - 1`):     3 bits at `[5 * N + 3 * (l - 1), 5 * N + 3 * (l - 1) + 3)`
- high bits   (`[5*N+3*(N-1), 64)`): 0
-/

/-! ## 1. Plain Peterson filter lock model -/

/-- Plain state for `N` processes: per-process `pc` and `level`, and per-level `victim`
for waiting levels `1 .. N - 1` (stored at index `l - 1`). -/
structure PlainState (N : Nat) where
  pc : Fin N → Nat
  level : Fin N → Nat
  victim : Fin (N - 1) → Nat

@[ext]
theorem PlainState.ext {N : Nat} {s1 s2 : PlainState N}
    (hpc : ∀ i, s1.pc i = s2.pc i)
    (hlevel : ∀ i, s1.level i = s2.level i)
    (hvictim : ∀ l, s1.victim l = s2.victim l) : s1 = s2 := by
  cases s1; cases s2
  congr 1 <;> funext x
  · exact hpc x
  · exact hlevel x
  · exact hvictim x

/-- Pointwise update of a `Fin`-indexed function. -/
def finUpdate {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun j => if j = i then v else f j

theorem finUpdate_self {α : Type} {n : Nat} (f : Fin n → α) (i : Fin n) (v : α) :
    finUpdate f i v i = v := by
  simp [finUpdate]

theorem finUpdate_ne {α : Type} {n : Nat} (f : Fin n → α) (i j : Fin n) (v : α) (h : j ≠ i) :
    finUpdate f i v j = f j := by
  simp [finUpdate, h]

/-- All-zero initial state. -/
def plainInit (N : Nat) : PlainState N :=
  { pc := fun _ => 0, level := fun _ => 0, victim := fun _ => 0 }

/-- Whether some other process `k ≠ i` is at level `≥ l`. -/
def plainConflict (N : Nat) (s : PlainState N) (i : Fin N) (l : Nat) : Bool :=
  (List.finRange N).any fun k => k != i && decide (s.level k ≥ l)

/-- Single-process transition of Peterson's filter lock (faithful to `lean/Natural.lean`). -/
def plainStepProc (N : Nat) (s : PlainState N) (i : Fin N) : Option (PlainState N) :=
  match s.pc i with
  | 0 => some { s with pc := finUpdate s.pc i 1, level := finUpdate s.level i 1 }
  | 1 =>
    let l := s.level i
    let victim' := if h : 1 ≤ l ∧ l < N then finUpdate s.victim ⟨l - 1, by omega⟩ i.val else s.victim
    some { s with pc := finUpdate s.pc i 2, victim := victim' }
  | 2 =>
    let l := s.level i
    let conflict := plainConflict N s i l
    let isVictim := if h : 1 ≤ l ∧ l < N then s.victim ⟨l - 1, by omega⟩ == i.val else false
    if conflict && isVictim then
      none
    else if l == N - 1 then
      some { s with pc := finUpdate s.pc i 3 }
    else
      some { s with pc := finUpdate s.pc i 1, level := finUpdate s.level i (l + 1) }
  | _ => some { s with pc := finUpdate s.pc i 0, level := finUpdate s.level i 0 }

/-- All successors of a plain state, iterating processes `0 .. N - 1`. -/
def plainSucc (N : Nat) (s : PlainState N) : List (PlainState N) :=
  (List.finRange N).filterMap (plainStepProc N s)

/-- Plain Peterson filter lock as a `TF.PLoopProof.Sys`. -/
def petersonSys (N : Nat) : TF.PLoopProof.Sys (PlainState N) where
  init := [plainInit N]
  succ := plainSucc N

/-- Plain violation check (faithful to `violates` in `lean/Natural.lean`). -/
def plainViolates (N : Nat) (s : PlainState N) : Bool :=
  ((List.finRange N).filter (fun i => s.pc i == 3)).length > 1

/-- Mutual exclusion: at most one process has `pc = 3`. -/
def mutex {N : Nat} (s : PlainState N) : Prop :=
  ∀ i j : Fin N, s.pc i = 3 → s.pc j = 3 → i = j

theorem plainViolates_eq_false_iff_mutex (N : Nat) (s : PlainState N) :
    plainViolates N s = false ↔ mutex s := by
  unfold plainViolates mutex
  have hnd : ((List.finRange N).filter (fun i => s.pc i == 3)).Nodup :=
    (List.nodup_finRange N).filter _
  have hmem : ∀ i : Fin N, i ∈ (List.finRange N).filter (fun i => s.pc i == 3) ↔ s.pc i = 3 := by
    intro i; simp
  generalize hL : (List.finRange N).filter (fun i => s.pc i == 3) = L at hnd hmem ⊢
  simp only [decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · intro hle i j hi hj
    have hiL : i ∈ L := (hmem i).mpr hi
    have hjL : j ∈ L := (hmem j).mpr hj
    cases L with
    | nil => simp at hiL
    | cons a tl =>
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hiL hjL
        exact hiL.trans hjL.symm
      | cons b rest =>
        simp at hle
  · intro hmut
    cases L with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil => simp
      | cons b rest =>
        have ha : s.pc a = 3 := (hmem a).mp (by simp)
        have hb : s.pc b = 3 := (hmem b).mp (by simp)
        have hab : a = b := hmut a b ha hb
        rw [List.nodup_cons] at hnd
        exact absurd (by simp [hab]) hnd.1

/-! ## 2. Packed Peterson step as a total function -/

@[inline] def pcW (w i : UInt64) : UInt64 := (w >>> (5 * i)) &&& 3
@[inline] def levelW (w i : UInt64) : UInt64 := (w >>> (5 * i + 2)) &&& 7
@[inline] def victimW (n w l : UInt64) : UInt64 := (w >>> (5 * n + 3 * (l - 1))) &&& 7

@[inline] def setPcW (w i v : UInt64) : UInt64 :=
  (w &&& ~~~(3 <<< (5 * i))) ||| (v <<< (5 * i))

@[inline] def setLevelW (w i v : UInt64) : UInt64 :=
  (w &&& ~~~(7 <<< (5 * i + 2))) ||| (v <<< (5 * i + 2))

@[inline] def setVictimW (n w l v : UInt64) : UInt64 :=
  let sh := 5 * n + 3 * (l - 1)
  (w &&& ~~~(7 <<< sh)) ||| (v <<< sh)

/-- Totalized `conflict` loop matching `PackedProved.lean`. -/
def conflictWLoop (N : Nat) (w i l : UInt64) (k : Nat) : Bool :=
  if _ : k < N then
    let ku := k.toUInt64
    if ku != i && levelW w ku ≥ l then true
    else conflictWLoop N w i l (k + 1)
  else false
termination_by N - k

def conflictW (N : Nat) (w i l : UInt64) : Bool :=
  conflictWLoop N w i l 0

/-- Totalized `critCount` loop matching `PackedProved.lean`. -/
def critCountWLoop (N : Nat) (w : UInt64) (i : Nat) (acc : UInt64) : UInt64 :=
  if _ : i < N then
    critCountWLoop N w (i + 1) (if pcW w i.toUInt64 == 3 then acc + 1 else acc)
  else acc
termination_by N - i

def critCountW (N : Nat) (w : UInt64) : UInt64 :=
  critCountWLoop N w 0 0

/-- Single-process packed transition matching `expand` in `PackedProved.lean`. -/
def stepProcW (N : Nat) (w i : UInt64) : Option UInt64 :=
  let nu := N.toUInt64
  let pc := pcW w i
  if pc == 0 then some (setPcW (setLevelW w i 1) i 1)
  else if pc == 1 then
    let l := levelW w i
    some (setPcW (setVictimW nu w l i) i 2)
  else if pc == 2 then
    let l := levelW w i
    if conflictW N w i l && victimW nu w l == i then none
    else if l == nu - 1 then some (setPcW w i 3)
    else some (setPcW (setLevelW w i (l + 1)) i 1)
  else some (setPcW (setLevelW w i 0) i 0)

/-- Totalized successor list matching `expand` in `PackedProved.lean`. -/
def succsWLoop (N : Nat) (w : UInt64) (i : Nat) : List UInt64 :=
  if _ : i < N then
    match stepProcW N w i.toUInt64 with
    | some w' => w' :: succsWLoop N w (i + 1)
    | none => succsWLoop N w (i + 1)
  else []
termination_by N - i

def succsW (N : Nat) (w : UInt64) : List UInt64 :=
  succsWLoop N w 0

/-- Packed mutual-exclusion check matching `!(critCount n s 0 0 > 1)` in `PackedProved.lean`. -/
def chkW (N : Nat) (w : UInt64) : Bool :=
  !(critCountW N w > 1)

/-! ## 3. Generic bit-field lemmas on `UInt64` -/

namespace PetersonRefine

private theorem uint64_toNat_toUInt64 {n : Nat} (hn : n < 2 ^ 64) :
    n.toUInt64.toNat = n := by
  simp [Nat.toUInt64, Nat.mod_eq_of_lt hn]

private theorem uint64_bit_false_of_lt {v : UInt64} {width b : Nat}
    (hv : v.toNat < 2 ^ width) (hb : b < 64) (hbw : width ≤ b) :
    v.toBitVec[b] = false := by
  rw [BitVec.getElem_eq_testBit_toNat]
  have hpow : 2 ^ width ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hbw
  exact Nat.testBit_lt_two_pow (by rw [UInt64.toNat_toBitVec]; omega)

private theorem mask3_bit_fin :
    ∀ k : Fin 64, (3 : UInt64).toBitVec[k.val] = decide (k.val < 2) := by
  decide

private theorem mask7_bit_fin :
    ∀ k : Fin 64, (7 : UInt64).toBitVec[k.val] = decide (k.val < 3) := by
  decide

private theorem mask3_bit (b : Nat) (hb : b < 64) :
    (3 : UInt64).toBitVec[b] = decide (b < 2) :=
  mask3_bit_fin ⟨b, hb⟩

private theorem mask7_bit (b : Nat) (hb : b < 64) :
    (7 : UInt64).toBitVec[b] = decide (b < 3) :=
  mask7_bit_fin ⟨b, hb⟩

private theorem shiftLeft_bit (x off : UInt64) (hoff : off.toNat < 64) (b : Nat) (hb : b < 64) :
    (x <<< off).toBitVec[b] =
      if h : off.toNat ≤ b then x.toBitVec[b - off.toNat]'(by omega) else false := by
  rw [UInt64.toBitVec_shiftLeft]
  have hmod : (off.toBitVec % 64#64).toNat = off.toNat := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec]
    exact Nat.mod_eq_of_lt hoff
  change (x.toBitVec <<< (off.toBitVec % 64#64).toNat)[b] = _
  rw [hmod, BitVec.getElem_shiftLeft]
  by_cases hlo : off.toNat ≤ b
  · have hnot : ¬ (b < off.toNat) := by omega
    simp [hlo, hnot]
  · have hlt : b < off.toNat := by omega
    simp [hlo, hlt]

private theorem shiftRight_bit (x off : UInt64) (hoff : off.toNat < 64) (b : Nat) (hb : b < 64) :
    (x >>> off).toBitVec[b] =
      if h : off.toNat + b < 64 then x.toBitVec[off.toNat + b]'h else false := by
  rw [UInt64.toBitVec_shiftRight]
  have hmod : (off.toBitVec % 64#64).toNat = off.toNat := by
    rw [BitVec.toNat_umod, UInt64.toNat_toBitVec]
    exact Nat.mod_eq_of_lt hoff
  change (x.toBitVec >>> (off.toBitVec % 64#64).toNat)[b] = _
  rw [hmod, BitVec.getElem_ushiftRight]
  split
  · rename_i hlt
    rw [BitVec.getLsbD_eq_getElem hlt]
  · rename_i hge
    rw [BitVec.getLsbD]
    exact Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem getField_bit (x off mask : UInt64) (width : Nat) (hw : 0 < width)
    (hmask : ∀ b (hb : b < 64), mask.toBitVec[b] = decide (b < width))
    (hoff : off.toNat + width ≤ 64) (b : Nat) (hb : b < 64) :
    ((x >>> off) &&& mask).toBitVec[b] =
      if h : b < width then x.toBitVec[off.toNat + b]'(by omega) else false := by
  rw [UInt64.toBitVec_and, BitVec.getElem_and, hmask b hb,
      shiftRight_bit x off (by omega) b hb]
  by_cases hbw : b < width
  · have hlt : off.toNat + b < 64 := by omega
    simp [hbw, hlt]
  · simp [hbw]

private theorem setField_bit (x off mask v : UInt64) (width : Nat) (hw : 0 < width)
    (hmask : ∀ b (hb : b < 64), mask.toBitVec[b] = decide (b < width))
    (hoff : off.toNat + width ≤ 64) (hv : v.toNat < 2 ^ width) (b : Nat) (hb : b < 64) :
    ((x &&& ~~~(mask <<< off)) ||| (v <<< off)).toBitVec[b] =
      if h : off.toNat ≤ b ∧ b < off.toNat + width then
        v.toBitVec[b - off.toNat]'(by omega)
      else
        x.toBitVec[b] := by
  rw [UInt64.toBitVec_or, BitVec.getElem_or,
      UInt64.toBitVec_and, BitVec.getElem_and,
      UInt64.toBitVec_not, BitVec.getElem_not,
      shiftLeft_bit mask off (by omega) b hb,
      shiftLeft_bit v off (by omega) b hb]
  by_cases hlo : off.toNat ≤ b
  · by_cases hhi : b < off.toNat + width
    · have hlt : b - off.toNat < width := by omega
      simp [hlo, hhi, hmask (b - off.toNat) (by omega), hlt]
    · have hge : width ≤ b - off.toNat := by omega
      have hvf : v.toBitVec[b - off.toNat]'(by omega) = false :=
        uint64_bit_false_of_lt hv (by omega) hge
      have hnot : ¬ (b - off.toNat < width) := by omega
      simp [hlo, hhi, hmask (b - off.toNat) (by omega), hnot, hvf]
  · simp [hlo]

private theorem getField_setField_same (x off mask v : UInt64) (width : Nat) (hw : 0 < width)
    (hmask : ∀ b (hb : b < 64), mask.toBitVec[b] = decide (b < width))
    (hoff : off.toNat + width ≤ 64) (hv : v.toNat < 2 ^ width) :
    ((((x &&& ~~~(mask <<< off)) ||| (v <<< off)) >>> off) &&& mask) = v := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro b hb
  rw [getField_bit _ off mask width hw hmask hoff b hb]
  split
  · rename_i hbw
    rw [setField_bit x off mask v width hw hmask hoff hv (off.toNat + b) (by omega)]
    have hin : off.toNat ≤ off.toNat + b ∧ off.toNat + b < off.toNat + width := by omega
    simp [hin]
  · rename_i hbw
    exact (uint64_bit_false_of_lt hv hb (by omega)).symm

private theorem getField_setField_disjoint (x off1 mask1 v off2 mask2 : UInt64) (w1 w2 : Nat)
    (hw1 : 0 < w1) (hw2 : 0 < w2)
    (hm1 : ∀ b (hb : b < 64), mask1.toBitVec[b] = decide (b < w1))
    (hm2 : ∀ b (hb : b < 64), mask2.toBitVec[b] = decide (b < w2))
    (ho1 : off1.toNat + w1 ≤ 64) (ho2 : off2.toNat + w2 ≤ 64)
    (hv : v.toNat < 2 ^ w1)
    (hdisj : off1.toNat + w1 ≤ off2.toNat ∨ off2.toNat + w2 ≤ off1.toNat) :
    ((((x &&& ~~~(mask1 <<< off1)) ||| (v <<< off1)) >>> off2) &&& mask2) =
      ((x >>> off2) &&& mask2) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro b hb
  rw [getField_bit _ off2 mask2 w2 hw2 hm2 ho2 b hb, getField_bit x off2 mask2 w2 hw2 hm2 ho2 b hb]
  split
  · rename_i hbw
    rw [setField_bit x off1 mask1 v w1 hw1 hm1 ho1 hv (off2.toNat + b) (by omega)]
    have hout : ¬ (off1.toNat ≤ off2.toNat + b ∧ off2.toNat + b < off1.toNat + w1) := by omega
    simp [hout]
  · rfl

private theorem high_setField (x off mask v : UInt64) (w tb : Nat) (hw : 0 < w)
    (hm : ∀ b (hb : b < 64), mask.toBitVec[b] = decide (b < w))
    (ho : off.toNat + w ≤ tb) (_htb : tb ≤ 64) (hv : v.toNat < 2 ^ w)
    (hx : ∀ b (hb : b < 64), tb ≤ b → x.toBitVec[b] = false) :
    ∀ b (hb : b < 64), tb ≤ b →
      ((x &&& ~~~(mask <<< off)) ||| (v <<< off)).toBitVec[b] = false := by
  intro b hb hge
  rw [setField_bit x off mask v w hw hm (by omega) hv b hb]
  have hout : ¬ (off.toNat ≤ b ∧ b < off.toNat + w) := by omega
  simp [hout, hx b hb hge]

/-! ### Arithmetic helpers for field bit offsets -/

private theorem pcOff_toNat {i : Nat} (hi : i < 8) :
    ((5 : UInt64) * i.toUInt64).toNat = 5 * i := by
  rw [UInt64.toNat_mul, uint64_toNat_toUInt64 (by omega)]
  have h5 : (5 : UInt64).toNat = 5 := rfl
  rw [h5, Nat.mod_eq_of_lt (by omega)]

private theorem levelOff_toNat {i : Nat} (hi : i < 8) :
    ((5 : UInt64) * i.toUInt64 + 2).toNat = 5 * i + 2 := by
  rw [UInt64.toNat_add, pcOff_toNat hi]
  have h2 : (2 : UInt64).toNat = 2 := rfl
  rw [h2, Nat.mod_eq_of_lt (by omega)]

private theorem victimOff_toNat {N l : Nat} (hN : N ≤ 8) (hl1 : 1 ≤ l) (hl2 : l < N) :
    ((5 : UInt64) * N.toUInt64 + 3 * (l.toUInt64 - 1)).toNat = 5 * N + 3 * (l - 1) := by
  have h1 : (1 : UInt64) ≤ l.toUInt64 := by
    rw [UInt64.le_iff_toNat_le, uint64_toNat_toUInt64 (by omega)]; exact hl1
  have hsub : (l.toUInt64 - 1).toNat = l - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ h1, uint64_toNat_toUInt64 (by omega)]; rfl
  have h5N : ((5 : UInt64) * N.toUInt64).toNat = 5 * N := by
    rw [UInt64.toNat_mul, uint64_toNat_toUInt64 (by omega)]
    have h5 : (5 : UInt64).toNat = 5 := rfl
    rw [h5, Nat.mod_eq_of_lt (by omega)]
  have h3l : ((3 : UInt64) * (l.toUInt64 - 1)).toNat = 3 * (l - 1) := by
    rw [UInt64.toNat_mul, hsub]
    have h3 : (3 : UInt64).toNat = 3 := rfl
    rw [h3, Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toNat_add, h5N, h3l, Nat.mod_eq_of_lt (by omega)]

private theorem pcW_lt_4 (w i : UInt64) : (pcW w i).toNat < 4 := by
  unfold pcW
  rw [UInt64.toNat_and]
  have h : (w >>> (5 * i)).toNat &&& (3 : UInt64).toNat ≤ (3 : UInt64).toNat := Nat.and_le_right
  have h3 : (3 : UInt64).toNat = 3 := rfl
  omega

private theorem levelW_lt_8 (w i : UInt64) : (levelW w i).toNat < 8 := by
  unfold levelW
  rw [UInt64.toNat_and]
  have h : (w >>> (5 * i + 2)).toNat &&& (7 : UInt64).toNat ≤ (7 : UInt64).toNat := Nat.and_le_right
  have h7 : (7 : UInt64).toNat = 7 := rfl
  omega

private theorem victimW_lt_8 (n w l : UInt64) : (victimW n w l).toNat < 8 := by
  unfold victimW
  rw [UInt64.toNat_and]
  have h : (w >>> (5 * n + 3 * (l - 1))).toNat &&& (7 : UInt64).toNat ≤ (7 : UInt64).toNat :=
    Nat.and_le_right
  have h7 : (7 : UInt64).toNat = 7 := rfl
  omega

/-! ### Specialized field read-after-write and frame lemmas -/

private theorem pcW_setPcW_same {w v : UInt64} {i : Nat} (hi : i < 8) (hv : v.toNat < 4) :
    pcW (setPcW w i.toUInt64 v) i.toUInt64 = v := by
  unfold pcW setPcW
  exact getField_setField_same w _ 3 v 2 (by omega) mask3_bit
    (by rw [pcOff_toNat hi]; omega) (by omega)

private theorem pcW_setPcW_ne {w v : UInt64} {i j : Nat} (hi : i < 8) (hj : j < 8) (hne : j ≠ i)
    (hv : v.toNat < 4) :
    pcW (setPcW w i.toUInt64 v) j.toUInt64 = pcW w j.toUInt64 := by
  unfold pcW setPcW
  exact getField_setField_disjoint w _ 3 v _ 3 2 2 (by omega) (by omega) mask3_bit mask3_bit
    (by rw [pcOff_toNat hi]; omega) (by rw [pcOff_toNat hj]; omega) (by omega)
    (by rw [pcOff_toNat hi, pcOff_toNat hj]; omega)

private theorem pcW_setLevelW {w v : UInt64} {i j : Nat} (hi : i < 8) (hj : j < 8)
    (hv : v.toNat < 8) :
    pcW (setLevelW w i.toUInt64 v) j.toUInt64 = pcW w j.toUInt64 := by
  unfold pcW setLevelW
  exact getField_setField_disjoint w _ 7 v _ 3 3 2 (by omega) (by omega) mask7_bit mask3_bit
    (by rw [levelOff_toNat hi]; omega) (by rw [pcOff_toNat hj]; omega) (by omega)
    (by rw [levelOff_toNat hi, pcOff_toNat hj]; omega)

private theorem pcW_setVictimW {w v : UInt64} {N l j : Nat} (hN : N ≤ 8)
    (hl1 : 1 ≤ l) (hl2 : l < N) (hj : j < N) (hv : v.toNat < 8) :
    pcW (setVictimW N.toUInt64 w l.toUInt64 v) j.toUInt64 = pcW w j.toUInt64 := by
  unfold pcW setVictimW
  exact getField_setField_disjoint w _ 7 v _ 3 3 2 (by omega) (by omega) mask7_bit mask3_bit
    (by rw [victimOff_toNat hN hl1 hl2]; omega) (by rw [pcOff_toNat (by omega)]; omega) (by omega)
    (by rw [victimOff_toNat hN hl1 hl2, pcOff_toNat (by omega)]; omega)

private theorem levelW_setPcW {w v : UInt64} {i j : Nat} (hi : i < 8) (hj : j < 8)
    (hv : v.toNat < 4) :
    levelW (setPcW w i.toUInt64 v) j.toUInt64 = levelW w j.toUInt64 := by
  unfold levelW setPcW
  exact getField_setField_disjoint w _ 3 v _ 7 2 3 (by omega) (by omega) mask3_bit mask7_bit
    (by rw [pcOff_toNat hi]; omega) (by rw [levelOff_toNat hj]; omega) (by omega)
    (by rw [pcOff_toNat hi, levelOff_toNat hj]; omega)

private theorem levelW_setLevelW_same {w v : UInt64} {i : Nat} (hi : i < 8) (hv : v.toNat < 8) :
    levelW (setLevelW w i.toUInt64 v) i.toUInt64 = v := by
  unfold levelW setLevelW
  exact getField_setField_same w _ 7 v 3 (by omega) mask7_bit
    (by rw [levelOff_toNat hi]; omega) (by omega)

private theorem levelW_setLevelW_ne {w v : UInt64} {i j : Nat} (hi : i < 8) (hj : j < 8)
    (hne : j ≠ i) (hv : v.toNat < 8) :
    levelW (setLevelW w i.toUInt64 v) j.toUInt64 = levelW w j.toUInt64 := by
  unfold levelW setLevelW
  exact getField_setField_disjoint w _ 7 v _ 7 3 3 (by omega) (by omega) mask7_bit mask7_bit
    (by rw [levelOff_toNat hi]; omega) (by rw [levelOff_toNat hj]; omega) (by omega)
    (by rw [levelOff_toNat hi, levelOff_toNat hj]; omega)

private theorem levelW_setVictimW {w v : UInt64} {N l j : Nat} (hN : N ≤ 8)
    (hl1 : 1 ≤ l) (hl2 : l < N) (hj : j < N) (hv : v.toNat < 8) :
    levelW (setVictimW N.toUInt64 w l.toUInt64 v) j.toUInt64 = levelW w j.toUInt64 := by
  unfold levelW setVictimW
  exact getField_setField_disjoint w _ 7 v _ 7 3 3 (by omega) (by omega) mask7_bit mask7_bit
    (by rw [victimOff_toNat hN hl1 hl2]; omega) (by rw [levelOff_toNat (by omega)]; omega) (by omega)
    (by rw [victimOff_toNat hN hl1 hl2, levelOff_toNat (by omega)]; omega)

private theorem victimW_setPcW {w v : UInt64} {N i l : Nat} (hN : N ≤ 8)
    (hi : i < N) (hl1 : 1 ≤ l) (hl2 : l < N) (hv : v.toNat < 4) :
    victimW N.toUInt64 (setPcW w i.toUInt64 v) l.toUInt64 = victimW N.toUInt64 w l.toUInt64 := by
  unfold victimW setPcW
  exact getField_setField_disjoint w _ 3 v _ 7 2 3 (by omega) (by omega) mask3_bit mask7_bit
    (by rw [pcOff_toNat (by omega)]; omega) (by rw [victimOff_toNat hN hl1 hl2]; omega) (by omega)
    (by rw [pcOff_toNat (by omega), victimOff_toNat hN hl1 hl2]; omega)

private theorem victimW_setLevelW {w v : UInt64} {N i l : Nat} (hN : N ≤ 8)
    (hi : i < N) (hl1 : 1 ≤ l) (hl2 : l < N) (hv : v.toNat < 8) :
    victimW N.toUInt64 (setLevelW w i.toUInt64 v) l.toUInt64 = victimW N.toUInt64 w l.toUInt64 := by
  unfold victimW setLevelW
  exact getField_setField_disjoint w _ 7 v _ 7 3 3 (by omega) (by omega) mask7_bit mask7_bit
    (by rw [levelOff_toNat (by omega)]; omega) (by rw [victimOff_toNat hN hl1 hl2]; omega) (by omega)
    (by rw [levelOff_toNat (by omega), victimOff_toNat hN hl1 hl2]; omega)

private theorem victimW_setVictimW_same {w v : UInt64} {N l : Nat} (hN : N ≤ 8)
    (hl1 : 1 ≤ l) (hl2 : l < N) (hv : v.toNat < 8) :
    victimW N.toUInt64 (setVictimW N.toUInt64 w l.toUInt64 v) l.toUInt64 = v := by
  unfold victimW setVictimW
  exact getField_setField_same w _ 7 v 3 (by omega) mask7_bit
    (by rw [victimOff_toNat hN hl1 hl2]; omega) (by omega)

private theorem victimW_setVictimW_ne {w v : UInt64} {N l1 l2 : Nat} (hN : N ≤ 8)
    (h1a : 1 ≤ l1) (h1b : l1 < N) (h2a : 1 ≤ l2) (h2b : l2 < N) (hne : l2 ≠ l1) (hv : v.toNat < 8) :
    victimW N.toUInt64 (setVictimW N.toUInt64 w l1.toUInt64 v) l2.toUInt64 =
      victimW N.toUInt64 w l2.toUInt64 := by
  unfold victimW setVictimW
  exact getField_setField_disjoint w _ 7 v _ 7 3 3 (by omega) (by omega) mask7_bit mask7_bit
    (by rw [victimOff_toNat hN h1a h1b]; omega) (by rw [victimOff_toNat hN h2a h2b]; omega) (by omega)
    (by rw [victimOff_toNat hN h1a h1b, victimOff_toNat hN h2a h2b]; omega)

/-! ### High-bit zero preservation -/

def totalBits (N : Nat) : Nat := 5 * N + 3 * (N - 1)

theorem totalBits_le_64_iff (N : Nat) : totalBits N ≤ 64 ↔ N ≤ 8 := by
  unfold totalBits; omega

private theorem high_setPcW {w v : UInt64} {N i : Nat} (hN : N ≤ 8) (hi : i < N) (hv : v.toNat < 4)
    (hw : ∀ b (hb : b < 64), totalBits N ≤ b → w.toBitVec[b] = false) :
    ∀ b (hb : b < 64), totalBits N ≤ b → (setPcW w i.toUInt64 v).toBitVec[b] = false := by
  unfold setPcW
  exact high_setField w _ 3 v 2 (totalBits N) (by omega) mask3_bit
    (by rw [pcOff_toNat (by omega)]; unfold totalBits; omega)
    (by unfold totalBits; omega) (by omega) hw

private theorem high_setLevelW {w v : UInt64} {N i : Nat} (hN : N ≤ 8) (hi : i < N) (hv : v.toNat < 8)
    (hw : ∀ b (hb : b < 64), totalBits N ≤ b → w.toBitVec[b] = false) :
    ∀ b (hb : b < 64), totalBits N ≤ b → (setLevelW w i.toUInt64 v).toBitVec[b] = false := by
  unfold setLevelW
  exact high_setField w _ 7 v 3 (totalBits N) (by omega) mask7_bit
    (by rw [levelOff_toNat (by omega)]; unfold totalBits; omega)
    (by unfold totalBits; omega) (by omega) hw

private theorem high_setVictimW {w v : UInt64} {N l : Nat} (hN : N ≤ 8)
    (hl1 : 1 ≤ l) (hl2 : l < N) (hv : v.toNat < 8)
    (hw : ∀ b (hb : b < 64), totalBits N ≤ b → w.toBitVec[b] = false) :
    ∀ b (hb : b < 64), totalBits N ≤ b →
      (setVictimW N.toUInt64 w l.toUInt64 v).toBitVec[b] = false := by
  unfold setVictimW
  exact high_setField w _ 7 v 3 (totalBits N) (by omega) mask7_bit
    (by rw [victimOff_toNat hN hl1 hl2]; unfold totalBits; omega)
    (by unfold totalBits; omega) (by omega) hw

/-! ### Loop specifications for `succsW`, `conflictW`, and `critCountW` -/

private theorem mem_succsWLoop_iff (N : Nat) (w : UInt64) :
    ∀ (k : Nat) (w' : UInt64),
      w' ∈ succsWLoop N w k ↔ ∃ j : Nat, k ≤ j ∧ j < N ∧ stepProcW N w j.toUInt64 = some w' := by
  intro k
  induction hrem : N - k generalizing k with
  | zero =>
    intro w'
    unfold succsWLoop
    have hge : ¬ (k < N) := by omega
    simp [hge]
    omega
  | succ rem ih =>
    intro w'
    unfold succsWLoop
    have hlt : k < N := by omega
    simp only [hlt, dite_true]
    cases hs : stepProcW N w k.toUInt64 with
    | none =>
      rw [ih (k + 1) (by omega) w']
      constructor
      · rintro ⟨j, hj1, hj2, hjs⟩; exact ⟨j, by omega, hj2, hjs⟩
      · rintro ⟨j, hj1, hj2, hjs⟩
        by_cases hjk : j = k
        · subst hjk; rw [hs] at hjs; cases hjs
        · exact ⟨j, by omega, hj2, hjs⟩
    | some v =>
      simp only [List.mem_cons, ih (k + 1) (by omega) w']
      constructor
      · rintro (rfl | ⟨j, hj1, hj2, hjs⟩)
        · exact ⟨k, Nat.le_refl _, hlt, hs⟩
        · exact ⟨j, by omega, hj2, hjs⟩
      · rintro ⟨j, hj1, hj2, hjs⟩
        by_cases hjk : j = k
        · subst hjk; rw [hs] at hjs; cases hjs; exact Or.inl rfl
        · exact Or.inr ⟨j, by omega, hj2, hjs⟩

private theorem mem_succsW_iff (N : Nat) (w w' : UInt64) :
    w' ∈ succsW N w ↔ ∃ i : Fin N, stepProcW N w i.val.toUInt64 = some w' := by
  unfold succsW
  rw [mem_succsWLoop_iff N w 0 w']
  constructor
  · rintro ⟨j, _, hj, hs⟩; exact ⟨⟨j, hj⟩, hs⟩
  · rintro ⟨i, hs⟩; exact ⟨i.val, Nat.zero_le _, i.isLt, hs⟩

private theorem conflictWLoop_eq_true_iff (N : Nat) (w i l : UInt64) :
    ∀ (k : Nat),
      conflictWLoop N w i l k = true ↔
        ∃ j : Nat, k ≤ j ∧ j < N ∧ j.toUInt64 ≠ i ∧ levelW w j.toUInt64 ≥ l := by
  intro k
  induction hrem : N - k generalizing k with
  | zero =>
    unfold conflictWLoop
    have hge : ¬ (k < N) := by omega
    simp [hge]
    omega
  | succ rem ih =>
    unfold conflictWLoop
    have hlt : k < N := by omega
    simp only [hlt, dite_true]
    by_cases hc : (k.toUInt64 != i && decide (levelW w k.toUInt64 ≥ l)) = true
    · simp only [hc, ite_true]
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
      exact ⟨fun _ => ⟨k, Nat.le_refl _, hlt, hc.1, hc.2⟩, fun _ => trivial⟩
    · have hcF : (k.toUInt64 != i && decide (levelW w k.toUInt64 ≥ l)) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcF, Bool.false_eq_true, ite_false]
      rw [ih (k + 1) (by omega)]
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_and] at hc
      constructor
      · rintro ⟨j, hj1, hj2, hne, hge⟩; exact ⟨j, by omega, hj2, hne, hge⟩
      · rintro ⟨j, hj1, hj2, hne, hge⟩
        by_cases hjk : j = k
        · subst hjk; exact absurd hge (hc hne)
        · exact ⟨j, by omega, hj2, hne, hge⟩

private theorem conflictW_eq_true_iff (N : Nat) (w i l : UInt64) :
    conflictW N w i l = true ↔
      ∃ k : Fin N, k.val.toUInt64 ≠ i ∧ levelW w k.val.toUInt64 ≥ l := by
  unfold conflictW
  rw [conflictWLoop_eq_true_iff N w i l 0]
  constructor
  · rintro ⟨j, _, hj, h1, h2⟩; exact ⟨⟨j, hj⟩, h1, h2⟩
  · rintro ⟨k, h1, h2⟩; exact ⟨k.val, Nat.zero_le _, k.isLt, h1, h2⟩

private def countCritFrom (N : Nat) (w : UInt64) (k : Nat) : Nat :=
  if _ : k < N then
    (if pcW w k.toUInt64 == 3 then 1 else 0) + countCritFrom N w (k + 1)
  else 0
termination_by N - k

private theorem critCountWLoop_toNat (N : Nat) (w : UInt64) :
    ∀ (k : Nat) (acc : UInt64), acc.toNat + (N - k) < 2 ^ 64 →
      (critCountWLoop N w k acc).toNat = acc.toNat + countCritFrom N w k := by
  intro k
  induction hrem : N - k generalizing k with
  | zero =>
    intro acc _
    unfold critCountWLoop countCritFrom
    have hge : ¬ (k < N) := by omega
    simp [hge]
  | succ rem ih =>
    intro acc hbound
    unfold critCountWLoop countCritFrom
    have hlt : k < N := by omega
    simp only [hlt, dite_true]
    by_cases hpc : (pcW w k.toUInt64 == 3) = true
    · simp only [hpc, ite_true]
      have hacc1 : (acc + 1).toNat = acc.toNat + 1 := by
        rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      rw [ih (k + 1) (by omega) (acc + 1) (by rw [hacc1]; omega), hacc1]
      omega
    · simp only [hpc, Bool.false_eq_true, ite_false]
      rw [ih (k + 1) (by omega) acc (by omega)]
      omega

private theorem countCritFrom_pos_of_mem (N : Nat) (w : UInt64) :
    ∀ (k j : Nat), k ≤ j → j < N → pcW w j.toUInt64 = 3 → 1 ≤ countCritFrom N w k := by
  intro k
  induction hrem : N - k generalizing k with
  | zero => intro j hk hj _; omega
  | succ rem ih =>
    intro j hk hj hpc
    unfold countCritFrom
    have hlt : k < N := by omega
    simp only [hlt, dite_true]
    by_cases hkj : k = j
    · subst hkj; simp [hpc]
    · have h1 := ih (k + 1) (by omega) j (by omega) hj hpc
      omega

private theorem countCritFrom_ge_two (N : Nat) (w : UInt64) :
    ∀ (k i j : Nat), k ≤ i → i < j → j < N →
      pcW w i.toUInt64 = 3 → pcW w j.toUInt64 = 3 → 2 ≤ countCritFrom N w k := by
  intro k
  induction hrem : N - k generalizing k with
  | zero => intro i j _ _ _ _ _; omega
  | succ rem ih =>
    intro i j hki hij hj hpi hpj
    unfold countCritFrom
    have hlt : k < N := by omega
    simp only [hlt, dite_true]
    by_cases hki' : k = i
    · subst hki'
      simp only [hpi, beq_self_eq_true, ite_true]
      have h1 := countCritFrom_pos_of_mem N w (k + 1) j (by omega) hj hpj
      omega
    · have h2 := ih (k + 1) (by omega) i j (by omega) hij hj hpi hpj
      omega

private theorem exists_of_countCritFrom_pos (N : Nat) (w : UInt64) :
    ∀ (k : Nat), 1 ≤ countCritFrom N w k →
      ∃ j : Nat, k ≤ j ∧ j < N ∧ pcW w j.toUInt64 = 3 := by
  intro k
  induction hrem : N - k generalizing k with
  | zero =>
    unfold countCritFrom
    have hge : ¬ (k < N) := by omega
    simp [hge]
  | succ rem ih =>
    unfold countCritFrom
    have hlt : k < N := by omega
    simp only [hlt, dite_true]
    by_cases hpc : pcW w k.toUInt64 = 3
    · intro _; exact ⟨k, Nat.le_refl _, hlt, hpc⟩
    · have hbeq : (pcW w k.toUInt64 == 3) = false := beq_false_of_ne hpc
      simp only [hbeq, Bool.false_eq_true, ite_false, Nat.zero_add]
      intro hpos
      obtain ⟨j, hj1, hj2, hjp⟩ := ih (k + 1) (by omega) hpos
      exact ⟨j, by omega, hj2, hjp⟩

private theorem exists_two_of_countCritFrom_ge_two (N : Nat) (w : UInt64) :
    ∀ (k : Nat), 2 ≤ countCritFrom N w k →
      ∃ i j : Nat, k ≤ i ∧ i < j ∧ j < N ∧ pcW w i.toUInt64 = 3 ∧ pcW w j.toUInt64 = 3 := by
  intro k
  induction hrem : N - k generalizing k with
  | zero =>
    unfold countCritFrom
    have hge : ¬ (k < N) := by omega
    simp [hge]
  | succ rem ih =>
    unfold countCritFrom
    have hlt : k < N := by omega
    simp only [hlt, dite_true]
    by_cases hpc : pcW w k.toUInt64 = 3
    · simp only [hpc, beq_self_eq_true, ite_true]
      intro hge
      obtain ⟨j, hj1, hj2, hjp⟩ := exists_of_countCritFrom_pos N w (k + 1) (by omega)
      exact ⟨k, j, Nat.le_refl _, by omega, hj2, hpc, hjp⟩
    · have hbeq : (pcW w k.toUInt64 == 3) = false := beq_false_of_ne hpc
      simp only [hbeq, Bool.false_eq_true, ite_false, Nat.zero_add]
      intro hge
      obtain ⟨i, j, hi, hij, hj, hpi, hpj⟩ := ih (k + 1) (by omega) hge
      exact ⟨i, j, by omega, hij, hj, hpi, hpj⟩

end PetersonRefine

/-! ## 4. The refinement relation `PetersonR` and `Impl` -/

open PetersonRefine

/-- Encoding relation between a plain state `s` and a packed word `w`:
every field read from `w` with the packed accessors equals the corresponding field of `s`,
all unused high bits are zero, and `s` satisfies the filter-lock level range invariant. -/
structure PetersonR (N : Nat) (s : PlainState N) (w : UInt64) : Prop where
  enc_pc : ∀ i : Fin N, (pcW w i.val.toUInt64).toNat = s.pc i
  enc_level : ∀ i : Fin N, (levelW w i.val.toUInt64).toNat = s.level i
  enc_victim : ∀ l : Fin (N - 1), (victimW N.toUInt64 w (l.val + 1).toUInt64).toNat = s.victim l
  high_zero : ∀ b (hb : b < 64), totalBits N ≤ b → w.toBitVec[b] = false
  wf_level_lt : ∀ i : Fin N, s.level i < N
  wf_level_pos : ∀ i : Fin N, (s.pc i = 1 ∨ s.pc i = 2) → 1 ≤ s.level i

theorem petersonR_init (N : Nat) : PetersonR N (plainInit N) 0 where
  enc_pc i := by simp [plainInit, pcW]
  enc_level i := by simp [plainInit, levelW]
  enc_victim l := by simp [plainInit, victimW]
  high_zero b hb _ := by simp
  wf_level_lt i := by have := i.isLt; simp [plainInit]; omega
  wf_level_pos i h := by simp [plainInit] at h

/-- Every reachable state of `petersonSys N` (for `N ≠ 1`) satisfies the level bounds,
so the `1 ≤ l ∧ l < N` guard in `plainStepProc` always holds on reachable states. -/
theorem reach_level_bounds {N : Nat} (hN : N ≠ 1) {s : PlainState N}
    (h : TF.PLoopProof.Reach (petersonSys N) s) :
    (∀ i : Fin N, s.level i < N) ∧
    (∀ i : Fin N, (s.pc i = 1 ∨ s.pc i = 2) → 1 ≤ s.level i) := by
  induction h with
  | init s hs =>
    simp only [petersonSys, List.mem_singleton] at hs
    subst hs
    exact ⟨(petersonR_init N).wf_level_lt, (petersonR_init N).wf_level_pos⟩
  | step s t _ ht ih =>
    obtain ⟨hlt, hpos⟩ := ih
    obtain ⟨i, _, hsp⟩ := List.mem_filterMap.mp ht
    have hN2 : 2 ≤ N := by have := i.isLt; omega
    unfold plainStepProc at hsp
    cases hpc : s.pc i with
    | zero =>
      simp only [hpc, Option.some.injEq] at hsp
      subst hsp
      refine ⟨fun j => ?_, fun j hj => ?_⟩
      · dsimp only
        by_cases hji : j = i
        · subst hji; rw [finUpdate_self]; omega
        · rw [finUpdate_ne _ _ _ _ hji]; exact hlt j
      · dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; rw [finUpdate_self]; omega
        · rw [finUpdate_ne _ _ _ _ hji] at hj ⊢; exact hpos j hj
    | succ k =>
      cases k with
      | zero =>
        simp only [hpc, Option.some.injEq] at hsp
        subst hsp
        refine ⟨hlt, fun j hj => ?_⟩
        dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; exact hpos j (Or.inl hpc)
        · rw [finUpdate_ne _ _ _ _ hji] at hj; exact hpos j hj
      | succ k' =>
        cases k' with
        | zero =>
          simp only [hpc] at hsp
          by_cases hblk : (plainConflict N s i (s.level i) &&
              if h : 1 ≤ s.level i ∧ s.level i < N then s.victim ⟨s.level i - 1, by omega⟩ == i.val else false) = true
          · simp only [hblk, ite_true] at hsp; cases hsp
          · have hblkF := Bool.eq_false_iff.mpr hblk
            simp only [hblkF, Bool.false_eq_true, ite_false] at hsp
            by_cases hlast : (s.level i == N - 1) = true
            · simp only [hlast, ite_true, Option.some.injEq] at hsp
              subst hsp
              refine ⟨hlt, fun j hj => ?_⟩
              dsimp only at hj ⊢
              by_cases hji : j = i
              · subst hji; rw [finUpdate_self] at hj; omega
              · rw [finUpdate_ne _ _ _ _ hji] at hj; exact hpos j hj
            · have hlastF := Bool.eq_false_iff.mpr hlast
              simp only [hlastF, Bool.false_eq_true, ite_false, Option.some.injEq] at hsp
              subst hsp
              have hli : s.level i < N := hlt i
              have hne : s.level i ≠ N - 1 := by
                intro heq; apply hlast; simp [heq]
              refine ⟨fun j => ?_, fun j hj => ?_⟩
              · dsimp only
                by_cases hji : j = i
                · subst hji; rw [finUpdate_self]; omega
                · rw [finUpdate_ne _ _ _ _ hji]; exact hlt j
              · dsimp only at hj ⊢
                by_cases hji : j = i
                · subst hji; rw [finUpdate_self]; omega
                · rw [finUpdate_ne _ _ _ _ hji] at hj ⊢; exact hpos j hj
        | succ _ =>
          simp only [hpc, Option.some.injEq] at hsp
          subst hsp
          refine ⟨fun j => ?_, fun j hj => ?_⟩
          · dsimp only
            by_cases hji : j = i
            · subst hji; rw [finUpdate_self]; omega
            · rw [finUpdate_ne _ _ _ _ hji]; exact hlt j
          · dsimp only at hj ⊢
            by_cases hji : j = i
            · subst hji; rw [finUpdate_self] at hj; omega
            · rw [finUpdate_ne _ _ _ _ hji] at hj ⊢; exact hpos j hj

/-- `PetersonR` uniquely determines all 64 bits of the packed word from the plain state. -/
theorem PetersonR.unique_word {N : Nat} (hN : N ≤ 8) {s : PlainState N} {w1 w2 : UInt64}
    (h1 : PetersonR N s w1) (h2 : PetersonR N s w2) : w1 = w2 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro b hb
  by_cases h5 : b < 5 * N
  · let i : Fin N := ⟨b / 5, by omega⟩
    let r : Nat := b % 5
    have hbr : 5 * i.val + r = b := by dsimp [i, r]; omega
    by_cases hr2 : r < 2
    · have hpc : pcW w1 i.val.toUInt64 = pcW w2 i.val.toUInt64 := by
        apply UInt64.toNat_inj.mp; rw [h1.enc_pc i, h2.enc_pc i]
      have hbit := congrArg (fun x : UInt64 => x.toBitVec[r]'(by omega)) hpc
      unfold pcW at hbit
      rw [getField_bit w1 _ 3 2 (by omega) mask3_bit (by rw [pcOff_toNat (by omega)]; omega) r (by omega),
          getField_bit w2 _ 3 2 (by omega) mask3_bit (by rw [pcOff_toNat (by omega)]; omega) r (by omega)] at hbit
      simp only [hr2, dite_true, pcOff_toNat (show i.val < 8 by omega)] at hbit
      simpa [hbr] using hbit
    · have hlev : levelW w1 i.val.toUInt64 = levelW w2 i.val.toUInt64 := by
        apply UInt64.toNat_inj.mp; rw [h1.enc_level i, h2.enc_level i]
      have hbit := congrArg (fun x : UInt64 => x.toBitVec[r - 2]'(by omega)) hlev
      unfold levelW at hbit
      rw [getField_bit w1 _ 7 3 (by omega) mask7_bit (by rw [levelOff_toNat (by omega)]; omega) (r - 2) (by omega),
          getField_bit w2 _ 7 3 (by omega) mask7_bit (by rw [levelOff_toNat (by omega)]; omega) (r - 2) (by omega)] at hbit
      have hrm : r - 2 < 3 := by dsimp [r]; omega
      simp only [hrm, dite_true, levelOff_toNat (show i.val < 8 by omega)] at hbit
      have hidx : 5 * i.val + 2 + (r - 2) = b := by omega
      simpa [hidx] using hbit
  · by_cases htb : b < totalBits N
    · have hN2 : 2 ≤ N := by unfold totalBits at htb; omega
      let l : Fin (N - 1) := ⟨(b - 5 * N) / 3, by unfold totalBits at htb; omega⟩
      let r : Nat := (b - 5 * N) % 3
      have hbr : 5 * N + 3 * l.val + r = b := by dsimp [l, r]; omega
      have hvic : victimW N.toUInt64 w1 (l.val + 1).toUInt64 = victimW N.toUInt64 w2 (l.val + 1).toUInt64 := by
        apply UInt64.toNat_inj.mp; rw [h1.enc_victim l, h2.enc_victim l]
      have hbit := congrArg (fun x : UInt64 => x.toBitVec[r]'(by omega)) hvic
      unfold victimW at hbit
      have hvoff : ((5 : UInt64) * N.toUInt64 + 3 * ((l.val + 1).toUInt64 - 1)).toNat = 5 * N + 3 * l.val := by
        simpa using victimOff_toNat hN (show 1 ≤ l.val + 1 by omega) (show l.val + 1 < N by omega)
      rw [getField_bit w1 _ 7 3 (by omega) mask7_bit (by rw [hvoff]; omega) r (by omega),
          getField_bit w2 _ 7 3 (by omega) mask7_bit (by rw [hvoff]; omega) r (by omega)] at hbit
      have hr3 : r < 3 := by dsimp [r]; omega
      simp only [hr3, dite_true, hvoff] at hbit
      simpa [hbr] using hbit
    · rw [h1.high_zero b hb (by omega), h2.high_zero b hb (by omega)]

theorem conflictW_eq_plainConflict {N : Nat} (hN : N ≤ 8) {s : PlainState N} {w : UInt64}
    (hR : PetersonR N s w) (i : Fin N) :
    conflictW N w i.val.toUInt64 (s.level i).toUInt64 = plainConflict N s i (s.level i) := by
  apply Bool.eq_iff_iff.mpr
  rw [conflictW_eq_true_iff]
  unfold plainConflict
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, hne, hge⟩
    refine ⟨k, List.mem_finRange k, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    have hne' : k ≠ i := by
      intro heq; subst heq; exact hne rfl
    have hge' : s.level k ≥ s.level i := by
      have h1 : (s.level i).toUInt64.toNat ≤ (levelW w k.val.toUInt64).toNat :=
        UInt64.le_iff_toNat_le.mp hge
      rw [hR.enc_level k, uint64_toNat_toUInt64 (by have := hR.wf_level_lt i; omega)] at h1
      exact h1
    exact ⟨hne', hge'⟩
  · rintro ⟨k, _, hc⟩
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
    refine ⟨k, ?_, ?_⟩
    · intro heq
      have hval : k.val = i.val := by
        have := congrArg UInt64.toNat heq
        rw [uint64_toNat_toUInt64 (by omega), uint64_toNat_toUInt64 (by omega)] at this
        exact this
      exact hc.1 (Fin.ext hval)
    · change (s.level i).toUInt64 ≤ levelW w k.val.toUInt64
      rw [UInt64.le_iff_toNat_le, hR.enc_level k,
          uint64_toNat_toUInt64 (by have := hR.wf_level_lt i; omega)]
      exact hc.2

theorem stepProc_rel {N : Nat} (hN : N ≠ 1 ∧ N ≤ 8) {s : PlainState N} {w : UInt64}
    (hR : PetersonR N s w) (i : Fin N) :
    (stepProcW N w i.val.toUInt64 = none ∧ plainStepProc N s i = none) ∨
    (∃ t w', stepProcW N w i.val.toUInt64 = some w' ∧ plainStepProc N s i = some t ∧ PetersonR N t w') := by
  have hN2 : 2 ≤ N := by have := i.isLt; omega
  have hN8 : N ≤ 8 := hN.2
  have hi8 : i.val < 8 := by omega
  have hpc_lt : s.pc i < 4 := by
    rw [← hR.enc_pc i]; exact pcW_lt_4 w i.val.toUInt64
  have hpcW : pcW w i.val.toUInt64 = (s.pc i).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [hR.enc_pc i, uint64_toNat_toUInt64 (by omega)]
  have hlevW : levelW w i.val.toUInt64 = (s.level i).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [hR.enc_level i, uint64_toNat_toUInt64 (by have := hR.wf_level_lt i; omega)]
  rcases (by omega : s.pc i = 0 ∨ s.pc i = 1 ∨ s.pc i = 2 ∨ s.pc i = 3) with h0 | h1 | h2 | h3
  · -- pc = 0: set level := 1, pc := 1
    right
    refine ⟨{ s with pc := finUpdate s.pc i 1, level := finUpdate s.level i 1 },
            setPcW (setLevelW w i.val.toUInt64 1) i.val.toUInt64 1, ?_, ?_, ?_⟩
    · unfold stepProcW; simp [hpcW, h0]
    · unfold plainStepProc; simp [h0]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only
        by_cases hji : j = i
        · subst hji
          rw [pcW_setPcW_same hi8 (by decide), finUpdate_self]; rfl
        · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          rw [pcW_setPcW_ne hi8 (by omega) hvne (by decide),
              pcW_setLevelW hi8 (by omega) (by decide),
              hR.enc_pc j, finUpdate_ne _ _ _ _ hji]
      · intro j; dsimp only
        by_cases hji : j = i
        · subst hji
          rw [levelW_setPcW hi8 hi8 (by decide),
              levelW_setLevelW_same hi8 (by decide), finUpdate_self]; rfl
        · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          rw [levelW_setPcW hi8 (by omega) (by decide),
              levelW_setLevelW_ne hi8 (by omega) hvne (by decide),
              hR.enc_level j, finUpdate_ne _ _ _ _ hji]
      · intro l; dsimp only
        rw [victimW_setPcW hN8 i.isLt (by omega) (by omega) (by decide),
            victimW_setLevelW hN8 i.isLt (by omega) (by omega) (by decide),
            hR.enc_victim l]
      · exact high_setPcW hN8 i.isLt (by decide)
          (high_setLevelW hN8 i.isLt (by decide) hR.high_zero)
      · intro j; dsimp only
        by_cases hji : j = i
        · subst hji; rw [finUpdate_self]; omega
        · rw [finUpdate_ne _ _ _ _ hji]; exact hR.wf_level_lt j
      · intro j hj; dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; rw [finUpdate_self]; omega
        · rw [finUpdate_ne _ _ _ _ hji] at hj ⊢
          exact hR.wf_level_pos j hj
  · -- pc = 1: set victim[l] := i, pc := 2
    have hl_pos : 1 ≤ s.level i := hR.wf_level_pos i (Or.inl h1)
    have hl_lt : s.level i < N := hR.wf_level_lt i
    have hl_bnd : 1 ≤ s.level i ∧ s.level i < N := ⟨hl_pos, hl_lt⟩
    let lFin : Fin (N - 1) := ⟨s.level i - 1, by omega⟩
    right
    refine ⟨{ s with pc := finUpdate s.pc i 2, victim := finUpdate s.victim lFin i.val },
            setPcW (setVictimW N.toUInt64 w (s.level i).toUInt64 i.val.toUInt64) i.val.toUInt64 2,
            ?_, ?_, ?_⟩
    · unfold stepProcW; simp [hpcW, h1, hlevW]
    · unfold plainStepProc; simp [h1, hl_bnd, lFin]
    · have hi_lt8 : i.val.toUInt64.toNat < 8 := by rw [uint64_toNat_toUInt64 (by omega)]; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only
        by_cases hji : j = i
        · subst hji
          rw [pcW_setPcW_same hi8 (by decide), finUpdate_self]; rfl
        · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          rw [pcW_setPcW_ne hi8 (by omega) hvne (by decide),
              pcW_setVictimW hN8 hl_pos hl_lt j.isLt hi_lt8,
              hR.enc_pc j, finUpdate_ne _ _ _ _ hji]
      · intro j; dsimp only
        rw [levelW_setPcW hi8 (by omega) (by decide),
            levelW_setVictimW hN8 hl_pos hl_lt j.isLt hi_lt8,
            hR.enc_level j]
      · intro l; dsimp only
        by_cases hll : l = lFin
        · subst hll
          have hl_eq : lFin.val + 1 = s.level i := by dsimp [lFin]; omega
          rw [hl_eq, victimW_setPcW hN8 i.isLt hl_pos hl_lt (by decide),
              victimW_setVictimW_same hN8 hl_pos hl_lt hi_lt8,
              uint64_toNat_toUInt64 (by omega), finUpdate_self]
        · have hne : l.val + 1 ≠ s.level i := by
            intro heq; apply hll; apply Fin.ext; dsimp [lFin]; omega
          rw [victimW_setPcW hN8 i.isLt (by omega) (by omega) (by decide),
              victimW_setVictimW_ne hN8 hl_pos hl_lt (by omega) (by omega) hne hi_lt8,
              hR.enc_victim l, finUpdate_ne _ _ _ _ hll]
      · exact high_setPcW hN8 i.isLt (by decide)
          (high_setVictimW hN8 hl_pos hl_lt hi_lt8 hR.high_zero)
      · exact hR.wf_level_lt
      · intro j hj; dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; exact hl_pos
        · rw [finUpdate_ne _ _ _ _ hji] at hj
          exact hR.wf_level_pos j hj
  · -- pc = 2: check conflict & victim; either blocked, enter CS (pc := 3), or next level
    have hl_pos : 1 ≤ s.level i := hR.wf_level_pos i (Or.inr h2)
    have hl_lt : s.level i < N := hR.wf_level_lt i
    have hl_bnd : 1 ≤ s.level i ∧ s.level i < N := ⟨hl_pos, hl_lt⟩
    let lFin : Fin (N - 1) := ⟨s.level i - 1, by omega⟩
    have hconf := conflictW_eq_plainConflict hN8 hR i
    have hvic : (victimW N.toUInt64 w (s.level i).toUInt64 == i.val.toUInt64) =
        (s.victim lFin == i.val) := by
      have hl_eq : lFin.val + 1 = s.level i := by dsimp [lFin]; omega
      have hv_enc : (victimW N.toUInt64 w (s.level i).toUInt64).toNat = s.victim lFin := by
        rw [← hl_eq]; exact hR.enc_victim lFin
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h; rw [← hv_enc, h, uint64_toNat_toUInt64 (by omega)]
      · intro h
        apply UInt64.toNat_inj.mp
        rw [hv_enc, uint64_toNat_toUInt64 (by omega), h]
    by_cases hblk : (plainConflict N s i (s.level i) && (s.victim lFin == i.val)) = true
    · left
      constructor
      · unfold stepProcW
        simp [hpcW, h2, hlevW, hconf, hvic, hblk]
      · unfold plainStepProc
        simp [h2, hl_bnd, lFin, hblk]
    · have hblkF : (plainConflict N s i (s.level i) && (s.victim lFin == i.val)) = false :=
        Bool.eq_false_iff.mpr hblk
      have hNm1 : (N.toUInt64 - 1).toNat = N - 1 := by
        have h1 : (1 : UInt64) ≤ N.toUInt64 := by
          rw [UInt64.le_iff_toNat_le, uint64_toNat_toUInt64 (by omega)]
          have h1n : (1 : UInt64).toNat = 1 := rfl
          rw [h1n]; omega
        rw [UInt64.toNat_sub_of_le _ _ h1, uint64_toNat_toUInt64 (by omega)]; rfl
      have hlast_eq : ((s.level i).toUInt64 == N.toUInt64 - 1) = (s.level i == N - 1) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq]
        constructor
        · intro h
          have := congrArg UInt64.toNat h
          rw [uint64_toNat_toUInt64 (by omega), hNm1] at this; exact this
        · intro h
          apply UInt64.toNat_inj.mp
          rw [uint64_toNat_toUInt64 (by omega), hNm1, h]
      by_cases hlast : s.level i = N - 1
      · -- Enter critical section: pc := 3
        right
        refine ⟨{ s with pc := finUpdate s.pc i 3 }, setPcW w i.val.toUInt64 3, ?_, ?_, ?_⟩
        · unfold stepProcW
          have hlastB : ((s.level i).toUInt64 == N.toUInt64 - 1) = true := by
            rw [hlast_eq]; simp [hlast]
          simp [hpcW, h2, hlevW, hconf, hvic, hblkF, hlastB]
        · unfold plainStepProc
          simp only [h2, hl_bnd]
          change (if (plainConflict N s i (s.level i) && (s.victim lFin == i.val)) = true then none
            else if (s.level i == N - 1) = true then some { s with pc := finUpdate s.pc i 3 }
            else some { s with pc := finUpdate s.pc i 1, level := finUpdate s.level i (s.level i + 1) }) = _
          simp only [hblkF, Bool.false_eq_true, ite_false]
          simp [hlast]
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; dsimp only
            by_cases hji : j = i
            · subst hji; rw [pcW_setPcW_same hi8 (by decide), finUpdate_self]; rfl
            · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              rw [pcW_setPcW_ne hi8 (by omega) hvne (by decide),
                  hR.enc_pc j, finUpdate_ne _ _ _ _ hji]
          · intro j; dsimp only
            rw [levelW_setPcW hi8 (by omega) (by decide), hR.enc_level j]
          · intro l; dsimp only
            rw [victimW_setPcW hN8 i.isLt (by omega) (by omega) (by decide), hR.enc_victim l]
          · exact high_setPcW hN8 i.isLt (by decide) hR.high_zero
          · exact hR.wf_level_lt
          · intro j hj; dsimp only at hj ⊢
            by_cases hji : j = i
            · subst hji; rw [finUpdate_self] at hj; omega
            · rw [finUpdate_ne _ _ _ _ hji] at hj; exact hR.wf_level_pos j hj
      · -- Advance level: pc := 1, level := l + 1
        have hlp1_lt : s.level i + 1 < N := by omega
        have hlp1_u : ((s.level i).toUInt64 + 1).toNat = s.level i + 1 := by
          rw [UInt64.toNat_add, uint64_toNat_toUInt64 (by omega)]
          have h1 : (1 : UInt64).toNat = 1 := rfl
          rw [h1, Nat.mod_eq_of_lt (by omega)]
        right
        refine ⟨{ s with pc := finUpdate s.pc i 1, level := finUpdate s.level i (s.level i + 1) },
                setPcW (setLevelW w i.val.toUInt64 ((s.level i).toUInt64 + 1)) i.val.toUInt64 1,
                ?_, ?_, ?_⟩
        · unfold stepProcW
          have hlastF : ((s.level i).toUInt64 == N.toUInt64 - 1) = false := by
            rw [hlast_eq]; exact beq_false_of_ne hlast
          simp [hpcW, h2, hlevW, hconf, hvic, hblkF, hlastF]
        · unfold plainStepProc
          have hlastF : (s.level i == N - 1) = false := beq_false_of_ne hlast
          simp only [h2, hl_bnd]
          change (if (plainConflict N s i (s.level i) && (s.victim lFin == i.val)) = true then none
            else if (s.level i == N - 1) = true then some { s with pc := finUpdate s.pc i 3 }
            else some { s with pc := finUpdate s.pc i 1, level := finUpdate s.level i (s.level i + 1) }) = _
          simp only [hblkF, hlastF, Bool.false_eq_true, ite_false]
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j; dsimp only
            by_cases hji : j = i
            · subst hji; rw [pcW_setPcW_same hi8 (by decide), finUpdate_self]; rfl
            · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              rw [pcW_setPcW_ne hi8 (by omega) hvne (by decide),
                  pcW_setLevelW hi8 (by omega) (by omega),
                  hR.enc_pc j, finUpdate_ne _ _ _ _ hji]
          · intro j; dsimp only
            by_cases hji : j = i
            · subst hji
              rw [levelW_setPcW hi8 hi8 (by decide),
                  levelW_setLevelW_same hi8 (by omega),
                  hlp1_u, finUpdate_self]
            · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
              rw [levelW_setPcW hi8 (by omega) (by decide),
                  levelW_setLevelW_ne hi8 (by omega) hvne (by omega),
                  hR.enc_level j, finUpdate_ne _ _ _ _ hji]
          · intro l; dsimp only
            rw [victimW_setPcW hN8 i.isLt (by omega) (by omega) (by decide),
                victimW_setLevelW hN8 i.isLt (by omega) (by omega) (by omega),
                hR.enc_victim l]
          · exact high_setPcW hN8 i.isLt (by decide)
              (high_setLevelW hN8 i.isLt (by omega) hR.high_zero)
          · intro j; dsimp only
            by_cases hji : j = i
            · subst hji; rw [finUpdate_self]; exact hlp1_lt
            · rw [finUpdate_ne _ _ _ _ hji]; exact hR.wf_level_lt j
          · intro j hj; dsimp only at hj ⊢
            by_cases hji : j = i
            · subst hji; rw [finUpdate_self]; omega
            · rw [finUpdate_ne _ _ _ _ hji] at hj ⊢
              exact hR.wf_level_pos j hj
  · -- pc = 3: leave critical section, set level := 0, pc := 0
    right
    refine ⟨{ s with pc := finUpdate s.pc i 0, level := finUpdate s.level i 0 },
            setPcW (setLevelW w i.val.toUInt64 0) i.val.toUInt64 0, ?_, ?_, ?_⟩
    · unfold stepProcW; simp [hpcW, h3]
    · unfold plainStepProc; simp [h3]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; dsimp only
        by_cases hji : j = i
        · subst hji; rw [pcW_setPcW_same hi8 (by decide), finUpdate_self]; rfl
        · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          rw [pcW_setPcW_ne hi8 (by omega) hvne (by decide),
              pcW_setLevelW hi8 (by omega) (by decide),
              hR.enc_pc j, finUpdate_ne _ _ _ _ hji]
      · intro j; dsimp only
        by_cases hji : j = i
        · subst hji
          rw [levelW_setPcW hi8 hi8 (by decide),
              levelW_setLevelW_same hi8 (by decide), finUpdate_self]; rfl
        · have hvne : j.val ≠ i.val := fun h => hji (Fin.ext h)
          rw [levelW_setPcW hi8 (by omega) (by decide),
              levelW_setLevelW_ne hi8 (by omega) hvne (by decide),
              hR.enc_level j, finUpdate_ne _ _ _ _ hji]
      · intro l; dsimp only
        rw [victimW_setPcW hN8 i.isLt (by omega) (by omega) (by decide),
            victimW_setLevelW hN8 i.isLt (by omega) (by omega) (by decide),
            hR.enc_victim l]
      · exact high_setPcW hN8 i.isLt (by decide)
          (high_setLevelW hN8 i.isLt (by decide) hR.high_zero)
      · intro j; dsimp only
        by_cases hji : j = i
        · subst hji; rw [finUpdate_self]; omega
        · rw [finUpdate_ne _ _ _ _ hji]; exact hR.wf_level_lt j
      · intro j hj; dsimp only at hj ⊢
        by_cases hji : j = i
        · subst hji; rw [finUpdate_self] at hj; omega
        · rw [finUpdate_ne _ _ _ _ hji] at hj ⊢
          exact hR.wf_level_pos j hj

theorem chkW_eq_true_iff_mutex {N : Nat} (hN : N ≤ 8) {s : PlainState N} {w : UInt64}
    (hR : PetersonR N s w) : chkW N w = true ↔ mutex s := by
  unfold chkW critCountW mutex
  have hcnt : (critCountWLoop N w 0 0).toNat = countCritFrom N w 0 := by
    have h := critCountWLoop_toNat N w 0 0 (by simp; omega)
    simpa using h
  have hle_iff : (!(critCountWLoop N w 0 0 > 1)) = true ↔ countCritFrom N w 0 ≤ 1 := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, gt_iff_lt, UInt64.lt_iff_toNat_lt, hcnt]
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [h1]; omega
  rw [hle_iff]
  constructor
  · intro hle i j hi hj
    apply Classical.byContradiction
    intro hne
    have hpi : pcW w i.val.toUInt64 = 3 := by
      apply UInt64.toNat_inj.mp; rw [hR.enc_pc i, hi]; rfl
    have hpj : pcW w j.val.toUInt64 = 3 := by
      apply UInt64.toNat_inj.mp; rw [hR.enc_pc j, hj]; rfl
    have hval_ne : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases (by omega : i.val < j.val ∨ j.val < i.val) with hlt | hlt
    · have h2 := countCritFrom_ge_two N w 0 i.val j.val (Nat.zero_le _) hlt j.isLt hpi hpj
      omega
    · have h2 := countCritFrom_ge_two N w 0 j.val i.val (Nat.zero_le _) hlt i.isLt hpj hpi
      omega
  · intro hmut
    apply Classical.byContradiction
    intro hgt
    obtain ⟨i, j, _, hij, hj, hpi, hpj⟩ := exists_two_of_countCritFrom_ge_two N w 0 (by omega)
    have hi : i < N := by omega
    have hsi : s.pc ⟨i, hi⟩ = 3 := by rw [← hR.enc_pc ⟨i, hi⟩, hpi]; rfl
    have hsj : s.pc ⟨j, hj⟩ = 3 := by rw [← hR.enc_pc ⟨j, hj⟩, hpj]; rfl
    have heq := hmut ⟨i, hi⟩ ⟨j, hj⟩ hsi hsj
    have hval : i = j := congrArg Fin.val heq
    omega

theorem chkW_eq_not_plainViolates {N : Nat} (hN : N ≤ 8) {s : PlainState N} {w : UInt64}
    (hR : PetersonR N s w) : chkW N w = !plainViolates N s := by
  apply Bool.eq_iff_iff.mpr
  rw [chkW_eq_true_iff_mutex hN hR, Bool.not_eq_true', plainViolates_eq_false_iff_mutex]

/-- `TF.PLoopProof.Impl` relating the plain Peterson model and the packed `UInt64` step
for every `N` supported by the packed layout (`N ≠ 1 ∧ N ≤ 8`, i.e., `N ∈ {0, 2, 3, 4, 5, 6, 7, 8}`). -/
def petersonImpl (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) :
    TF.PLoopProof.Impl (petersonSys N) (succsW N) (chkW N) mutex where
  R := PetersonR N
  step_fwd := by
    intro s w hR _ w' hw'
    obtain ⟨i, hstep⟩ := (mem_succsW_iff N w w').mp hw'
    rcases stepProc_rel hN hR i with ⟨hnone, _⟩ | ⟨t, w'', hsw, hsp, hRt⟩
    · rw [hnone] at hstep; cases hstep
    · rw [hsw] at hstep; cases hstep
      exact ⟨t, List.mem_filterMap.mpr ⟨i, List.mem_finRange i, hsp⟩, hRt⟩
  step_bwd := by
    intro s w hR _ t ht
    obtain ⟨i, _, hsp⟩ := List.mem_filterMap.mp ht
    rcases stepProc_rel hN hR i with ⟨_, hnone⟩ | ⟨t', w', hsw, hsp', hRt⟩
    · rw [hnone] at hsp; cases hsp
    · rw [hsp'] at hsp; cases hsp
      exact ⟨w', (mem_succsW_iff N w w').mpr ⟨i, hsw⟩, hRt⟩
  chk_spec := by
    intro s w hR hchk
    exact (chkW_eq_true_iff_mutex hN.2 hR).mp hchk

/-! ## 5. Headline soundness theorems -/

/-- Full soundness of the batched search loop (`runW`) with `TF.PLoop.tblVSet` for packed Peterson. -/
theorem peterson_sound_full (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (cap0 : Nat) (hcap0 : 0 < cap0) (B fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t}) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) [0] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t})
    (hr : @TF.PLoopProof.runW _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
            (succsW N) (chkW N) B fuel V0 F0 [] = .done W) :
    (∀ s, TF.PLoopProof.Reach (petersonSys N) s →
        ∃ k, @TF.PLoopProof.VSet.Mem _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) W k ∧
          PetersonR N s k) ∧
    (∀ k, @TF.PLoopProof.VSet.Mem _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) W k →
        ∃ s, TF.PLoopProof.Reach (petersonSys N) s ∧ PetersonR N s k) ∧
    (∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s) :=
  @TF.PLoopProof.runW_sound _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
    (PlainState N) (petersonSys N) (succsW N) (chkW N) mutex
    (petersonImpl N hN) [0]
    (by intro k hk; simp at hk; subst hk; exact ⟨plainInit N, by simp [petersonSys], petersonR_init N⟩)
    (by intro s hs; simp [petersonSys] at hs; subst hs; exact ⟨0, by simp, petersonR_init N⟩)
    B fuel V0 F0 hs W hr

/-- **Headline theorem (`runW_sound` + `tblVSet`)**: a finished batched packed search proves
mutual exclusion for every reachable state of the plain Peterson filter lock model. -/
theorem peterson_sound (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (cap0 : Nat) (hcap0 : 0 < cap0) (B fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t}) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) [0] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t})
    (hr : @TF.PLoopProof.runW _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
            (succsW N) (chkW N) B fuel V0 F0 [] = .done W) :
    ∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s :=
  (peterson_sound_full N hN cap0 hcap0 B fuel V0 F0 hs W hr).2.2

/-- Full soundness of the level-synchronous search loop (`run`) with `TF.PLoop.tblVSet`. -/
theorem peterson_run_sound_full (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (cap0 : Nat) (hcap0 : 0 < cap0) (fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t}) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) [0] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t})
    (hr : @TF.PLoopProof.run _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
            (succsW N) (chkW N) fuel V0 F0 = .done W) :
    (∀ s, TF.PLoopProof.Reach (petersonSys N) s →
        ∃ k, @TF.PLoopProof.VSet.Mem _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) W k ∧
          PetersonR N s k) ∧
    (∀ k, @TF.PLoopProof.VSet.Mem _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) W k →
        ∃ s, TF.PLoopProof.Reach (petersonSys N) s ∧ PetersonR N s k) ∧
    (∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s) :=
  @TF.PLoopProof.run_sound _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
    (PlainState N) (petersonSys N) (succsW N) (chkW N) mutex
    (petersonImpl N hN) [0]
    (by intro k hk; simp at hk; subst hk; exact ⟨plainInit N, by simp [petersonSys], petersonR_init N⟩)
    (by intro s hs; simp [petersonSys] at hs; subst hs; exact ⟨0, by simp, petersonR_init N⟩)
    fuel V0 F0 hs W hr

/-- Level-synchronous soundness (`run_sound` + `tblVSet`): a finished level-synchronous
packed search proves mutual exclusion for the plain Peterson model. -/
theorem peterson_run_sound (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (cap0 : Nat) (hcap0 : 0 < cap0) (fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t}) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) [0] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t})
    (hr : @TF.PLoopProof.run _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
            (succsW N) (chkW N) fuel V0 F0 = .done W) :
    ∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s :=
  (peterson_run_sound_full N hN cap0 hcap0 fuel V0 F0 hs W hr).2.2

/-- Sharded-table soundness (`runW_sound` + `shardVSet`). -/
theorem peterson_shard_sound (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (nSh cap0 : Nat) (hnSh : 0 < nSh) (hcap0 : 0 < cap0) (B fuel : Nat)
    (V0 : TF.PLoop.ShardArr UInt64 nSh) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.shardVSet UInt64 nSh cap0 hnSh hcap0) [0] = some (V0, F0))
    (W : TF.PLoop.ShardArr UInt64 nSh)
    (hr : @TF.PLoopProof.runW _ UInt64 (TF.PLoop.shardVSet UInt64 nSh cap0 hnSh hcap0)
            (succsW N) (chkW N) B fuel V0 F0 [] = .done W) :
    ∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s :=
  (@TF.PLoopProof.runW_sound _ UInt64 (TF.PLoop.shardVSet UInt64 nSh cap0 hnSh hcap0)
    (PlainState N) (petersonSys N) (succsW N) (chkW N) mutex
    (petersonImpl N hN) [0]
    (by intro k hk; simp at hk; subst hk; exact ⟨plainInit N, by simp [petersonSys], petersonR_init N⟩)
    (by intro s hs; simp [petersonSys] at hs; subst hs; exact ⟨0, by simp, petersonR_init N⟩)
    B fuel V0 F0 hs W hr).2.2

/-! ## 6. Lift to `PackedState` and concrete `N = 4, 5, 6` instances -/

def succsP (N : Nat) (s : PackedState) : List PackedState :=
  (succsW N s.bits).map PackedState.mk

def chkP (N : Nat) (s : PackedState) : Bool :=
  chkW N s.bits

def petersonImplP (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) :
    TF.PLoopProof.Impl (petersonSys N) (succsP N) (chkP N) mutex where
  R s p := PetersonR N s p.bits
  step_fwd := by
    intro s p hR hchk p' hp'
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hp'
    exact (petersonImpl N hN).step_fwd s p.bits hR hchk w' hw'
  step_bwd := by
    intro s p hR hchk t ht
    obtain ⟨w', hw', hRt⟩ := (petersonImpl N hN).step_bwd s p.bits hR hchk t ht
    exact ⟨⟨w'⟩, List.mem_map.mpr ⟨w', hw', rfl⟩, hRt⟩
  chk_spec := by
    intro s p hR hchk
    exact (petersonImpl N hN).chk_spec s p.bits hR hchk

theorem peterson_sound_packed (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (cap0 : Nat) (hcap0 : 0 < cap0) (B fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF PackedState t}) (F0 : List PackedState)
    (hs : @TF.PLoopProof.start _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0) [⟨0⟩] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF PackedState t})
    (hr : @TF.PLoopProof.runW _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0)
            (succsP N) (chkP N) B fuel V0 F0 [] = .done W) :
    ∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s :=
  (@TF.PLoopProof.runW_sound _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0)
    (PlainState N) (petersonSys N) (succsP N) (chkP N) mutex
    (petersonImplP N hN) [⟨0⟩]
    (by intro k hk; simp at hk; subst hk; exact ⟨plainInit N, by simp [petersonSys], petersonR_init N⟩)
    (by intro s hs; simp [petersonSys] at hs; subst hs; exact ⟨⟨0⟩, by simp, petersonR_init N⟩)
    B fuel V0 F0 hs W hr).2.2

/-- Concrete `Impl` and soundness instances for `N = 4, 5, 6`. -/
def petersonImpl_4 : TF.PLoopProof.Impl (petersonSys 4) (succsW 4) (chkW 4) mutex :=
  petersonImpl 4 (by omega)

def petersonImpl_5 : TF.PLoopProof.Impl (petersonSys 5) (succsW 5) (chkW 5) mutex :=
  petersonImpl 5 (by omega)

def petersonImpl_6 : TF.PLoopProof.Impl (petersonSys 6) (succsW 6) (chkW 6) mutex :=
  petersonImpl 6 (by omega)

theorem peterson_sound_4
    (cap0 : Nat) (hcap0 : 0 < cap0) (B fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t}) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) [0] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t})
    (hr : @TF.PLoopProof.runW _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
            (succsW 4) (chkW 4) B fuel V0 F0 [] = .done W) :
    ∀ s, TF.PLoopProof.Reach (petersonSys 4) s → mutex s :=
  peterson_sound 4 (by omega) cap0 hcap0 B fuel V0 F0 hs W hr

theorem peterson_sound_5
    (cap0 : Nat) (hcap0 : 0 < cap0) (B fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t}) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) [0] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t})
    (hr : @TF.PLoopProof.runW _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
            (succsW 5) (chkW 5) B fuel V0 F0 [] = .done W) :
    ∀ s, TF.PLoopProof.Reach (petersonSys 5) s → mutex s :=
  peterson_sound 5 (by omega) cap0 hcap0 B fuel V0 F0 hs W hr

theorem peterson_sound_6
    (cap0 : Nat) (hcap0 : 0 < cap0) (B fuel : Nat)
    (V0 : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t}) (F0 : List UInt64)
    (hs : @TF.PLoopProof.start _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0) [0] = some (V0, F0))
    (W : {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF UInt64 t})
    (hr : @TF.PLoopProof.runW _ UInt64 (TF.PLoop.tblVSet UInt64 cap0 hcap0)
            (succsW 6) (chkW 6) B fuel V0 F0 [] = .done W) :
    ∀ s, TF.PLoopProof.Reach (petersonSys 6) s → mutex s :=
  peterson_sound 6 (by omega) cap0 hcap0 B fuel V0 F0 hs W hr
