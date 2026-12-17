import PackedLoop
import PackedLoopProof

/-! # The packed table is a visited set (milestone E2)

`Tbl` (open addressing, one flag byte per slot, records inline) and the 64-shard array of them are
instances of `TF.PLoopProof.VSet`. Membership is "some occupied slot holds the key", so what is
proved is: every occupied slot holds an inserted key, after `insert k` some slot holds `k`, and a
rehash (growth) keeps the set of held keys. There is no probe-chain invariant and no count: a
lookup that missed a present key would only insert it twice, which the loop's soundness does not
depend on (`PackedLoopProof`). A probe that finds neither the key nor a free slot answers `none`. -/

set_option linter.deprecated false

set_option linter.deprecated false

namespace TF.PLoop

open ByteArray

theorem word_rt (w : UInt64) :
    w.toUInt8.toUInt64 ||| ((w >>> 8).toUInt8.toUInt64 <<< 8) ||| ((w >>> 16).toUInt8.toUInt64 <<< 16) |||
    ((w >>> 24).toUInt8.toUInt64 <<< 24) ||| ((w >>> 32).toUInt8.toUInt64 <<< 32) |||
    ((w >>> 40).toUInt8.toUInt64 <<< 40) ||| ((w >>> 48).toUInt8.toUInt64 <<< 48) |||
    ((w >>> 56).toUInt8.toUInt64 <<< 56) = w := by
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have h8 : ∀ (x : BitVec 64) (j : Nat) (hj : j < 64), (x % 256#64)[j] = (decide (j < 8) && x[j]) := by
    intro x j hj
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_umod, show (256#64).toNat = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, BitVec.getElem_eq_testBit_toNat]
  simp [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_shiftRight, BitVec.getElem_or, BitVec.getElem_shiftLeft, h8, BitVec.getElem_ushiftRight]
  rcases (by omega : (0 ≤ i ∧ i < 8) ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64)) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · simp [decide_eq_true (show i < 8 from by omega), decide_eq_true (show i < 16 from by omega), decide_eq_true (show i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_true (show i - 8 < 8 from by omega), decide_eq_true (show i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega)]
  · have e : 8 + (i - 8) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_true (show i < 16 from by omega), decide_eq_true (show i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_true (show i - 8 < 8 from by omega), decide_eq_true (show i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 16 + (i - 16) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_true (show i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_true (show i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 24 + (i - 24) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_true (show i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_true (show i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 32 + (i - 32) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_true (show i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_true (show i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 40 + (i - 40) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_false (show ¬ i < 40 from by omega), decide_eq_true (show i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_false (show ¬ i - 32 < 8 from by omega), decide_eq_true (show i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 48 + (i - 48) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_false (show ¬ i < 40 from by omega), decide_eq_false (show ¬ i < 48 from by omega), decide_eq_true (show i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_false (show ¬ i - 32 < 8 from by omega), decide_eq_false (show ¬ i - 40 < 8 from by omega), decide_eq_true (show i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]
  · have e : 56 + (i - 56) = i := by omega
    simp [decide_eq_false (show ¬ i < 8 from by omega), decide_eq_false (show ¬ i < 16 from by omega), decide_eq_false (show ¬ i < 24 from by omega), decide_eq_false (show ¬ i < 32 from by omega), decide_eq_false (show ¬ i < 40 from by omega), decide_eq_false (show ¬ i < 48 from by omega), decide_eq_false (show ¬ i < 56 from by omega), decide_eq_false (show ¬ i - 8 < 8 from by omega), decide_eq_false (show ¬ i - 16 < 8 from by omega), decide_eq_false (show ¬ i - 24 < 8 from by omega), decide_eq_false (show ¬ i - 32 < 8 from by omega), decide_eq_false (show ¬ i - 40 < 8 from by omega), decide_eq_false (show ¬ i - 48 < 8 from by omega), decide_eq_true (show i - 56 < 8 from by omega), e, BitVec.getLsbD_eq_getElem hi]

theorem get!_eq (t : ByteArray) (i : Nat) : t.get! i = t[i]! := by
  show t.data[i]! = t[i]!
  by_cases h : i < t.size
  · rw [getElem!_pos t i h, getElem!_pos t.data i h]; rfl
  · rw [getElem!_neg t i h, getElem!_neg t.data i h]


theorem size_wr (t : ByteArray) (o : Nat) (w : UInt64) : (wr t o w).size = t.size := by
  simp [wr]

theorem get!_wr (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) (j : Nat) :
    (wr t o w).get! j =
      if j = o then w.toUInt8 else if j = o + 1 then (w >>> 8).toUInt8 else if j = o + 2 then (w >>> 16).toUInt8
      else if j = o + 3 then (w >>> 24).toUInt8 else if j = o + 4 then (w >>> 32).toUInt8
      else if j = o + 5 then (w >>> 40).toUInt8 else if j = o + 6 then (w >>> 48).toUInt8
      else if j = o + 7 then (w >>> 56).toUInt8 else t.get! j := by
  simp only [wr, get!_eq]
  simp (disch := (simp only [size_set!]; omega)) only [getElem!_set!]
  rcases (by omega : j < o ∨ j = o ∨ j = o + 1 ∨ j = o + 2 ∨ j = o + 3 ∨ j = o + 4 ∨ j = o + 5 ∨ j = o + 6 ∨
      j = o + 7 ∨ o + 8 ≤ j) with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
  · simp [show o ≠ j by omega, show o + 1 ≠ j by omega, show o + 2 ≠ j by omega, show o + 3 ≠ j by omega, show o + 4 ≠ j by omega, show o + 5 ≠ j by omega, show o + 6 ≠ j by omega, show o + 7 ≠ j by omega, show j ≠ o by omega, show j ≠ o + 1 by omega, show j ≠ o + 2 by omega, show j ≠ o + 3 by omega, show j ≠ o + 4 by omega, show j ≠ o + 5 by omega, show j ≠ o + 6 by omega, show j ≠ o + 7 by omega]
  · subst h0; simp (disch := first | omega | (simp only [size_wr]; omega)) [getElem!_set!_self]
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · subst h0; simp
  · simp [show o ≠ j by omega, show o + 1 ≠ j by omega, show o + 2 ≠ j by omega, show o + 3 ≠ j by omega, show o + 4 ≠ j by omega, show o + 5 ≠ j by omega, show o + 6 ≠ j by omega, show o + 7 ≠ j by omega, show j ≠ o by omega, show j ≠ o + 1 by omega, show j ≠ o + 2 by omega, show j ≠ o + 3 by omega, show j ≠ o + 4 by omega, show j ≠ o + 5 by omega, show j ≠ o + 6 by omega, show j ≠ o + 7 by omega]

theorem rd_wr_same (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) : rd (wr t o w) o = w := by
  simp only [rd, get!_wr t o w h]
  simp
  exact word_rt w

theorem rd_wr_ne (t : ByteArray) (o o' : Nat) (w : UInt64) (h : o + 8 ≤ t.size) (hd : o' + 8 ≤ o ∨ o + 8 ≤ o') :
    rd (wr t o w) o' = rd t o' := by
  simp only [rd, get!_wr t o w h]
  simp (disch := first | omega | (simp only [size_wr]; omega)) [if_neg]

theorem get!_wr_out (t : ByteArray) (o : Nat) (w : UInt64) (h : o + 8 ≤ t.size) (j : Nat)
    (hj : j < o ∨ o + 8 ≤ j) : (wr t o w).get! j = t.get! j := by
  rw [get!_wr t o w h j]
  simp (disch := omega) [if_neg]

theorem rd_congr (t t' : ByteArray) (o : Nat) (h : ∀ j, o ≤ j → j < o + 8 → t.get! j = t'.get! j) :
    rd t o = rd t' o := by
  simp only [rd]
  rw [h o (by omega) (by omega), h (o + 1) (by omega) (by omega), h (o + 2) (by omega) (by omega),
    h (o + 3) (by omega) (by omega), h (o + 4) (by omega) (by omega), h (o + 5) (by omega) (by omega),
    h (o + 6) (by omega) (by omega), h (o + 7) (by omega) (by omega)]

/-- Reading a word after later writes elsewhere, then the write that put it there. -/
macro "rdw" : tactic =>
  `(tactic| (repeat rw [rd_wr_ne _ _ _ _ (by first | omega | (simp only [size_wr]; omega)) (by omega)]
             rw [rd_wr_same _ _ _ (by first | omega | (simp only [size_wr]; omega))]))

/-- Reading a word after writes that are all elsewhere. -/
macro "rdn" : tactic =>
  `(tactic| (repeat rw [rd_wr_ne _ _ _ _ (by first | omega | (simp only [size_wr]; omega)) (by omega)]))

macro "gout" : tactic =>
  `(tactic| (repeat rw [get!_wr_out _ _ _ (by first | omega | (simp only [size_wr]; omega)) _ (by omega)]))

/-- What a record layout must satisfy for the table: reading is the inverse of writing, a write
touches only its own bytes, a read looks only at its own bytes, and the key test is equality with
the key read. -/
class PRecLaws (K : Type) [PRec K] : Prop where
  nw_pos : 0 < PRec.nw K
  eqAt_iff : ∀ (k : K) d o, PRec.eqAt k d o = true ↔ PRec.readAt (K := K) d o = k
  readAt_write : ∀ (k : K) d o, o + 8 * PRec.nw K ≤ d.size → PRec.readAt (K := K) (PRec.writeAt k d o) o = k
  frame_write : ∀ (k : K) d o j, o + 8 * PRec.nw K ≤ d.size → (j < o ∨ o + 8 * PRec.nw K ≤ j) →
    (PRec.writeAt k d o).get! j = d.get! j
  readAt_congr : ∀ d d' o, (∀ j, o ≤ j → j < o + 8 * PRec.nw K → d.get! j = d'.get! j) →
    PRec.readAt (K := K) d o = PRec.readAt (K := K) d' o
  size_write : ∀ (k : K) d o, (PRec.writeAt k d o).size = d.size

instance : PRecLaws UInt64 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; simp [PRec.eqAt, PRec.readAt]
  readAt_write := by
    intro k d o h; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; rdw
  frame_write := by
    intro k d o j h hj; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    exact rd_congr _ _ _ (fun j h1 h2 => h j h1 (by omega))
  size_write := by intro k d o; simp [PRec.writeAt, size_wr]

instance : PRecLaws TF.WStep.W2 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; cases k; simp [PRec.eqAt, PRec.readAt, and_assoc]
  readAt_write := by
    intro k d o h; cases k; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1 <;> rdw
  frame_write := by
    intro k d o j h hj; cases k; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1 <;> exact rd_congr _ _ _ (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by intro k d o; cases k; simp [PRec.writeAt, size_wr]

instance : PRecLaws TF.WStep.W3 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; cases k; simp [PRec.eqAt, PRec.readAt, and_assoc]
  readAt_write := by
    intro k d o h; cases k; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1 <;> rdw
  frame_write := by
    intro k d o j h hj; cases k; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1 <;> exact rd_congr _ _ _ (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by intro k d o; cases k; simp [PRec.writeAt, size_wr]

instance : PRecLaws TF.WStep.W4 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; cases k; simp [PRec.eqAt, PRec.readAt, and_assoc]
  readAt_write := by
    intro k d o h; cases k; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1 <;> rdw
  frame_write := by
    intro k d o j h hj; cases k; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1 <;> exact rd_congr _ _ _ (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by intro k d o; cases k; simp [PRec.writeAt, size_wr]

instance : PRecLaws TF.WStep.W5 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; cases k; simp [PRec.eqAt, PRec.readAt, and_assoc]
  readAt_write := by
    intro k d o h; cases k; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1 <;> rdw
  frame_write := by
    intro k d o j h hj; cases k; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1 <;> exact rd_congr _ _ _ (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by intro k d o; cases k; simp [PRec.writeAt, size_wr]

instance : PRecLaws TF.WStep.W6 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; cases k; simp [PRec.eqAt, PRec.readAt, and_assoc]
  readAt_write := by
    intro k d o h; cases k; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1 <;> rdw
  frame_write := by
    intro k d o j h hj; cases k; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1 <;> exact rd_congr _ _ _ (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by intro k d o; cases k; simp [PRec.writeAt, size_wr]

instance : PRecLaws TF.WStep.W7 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; cases k; simp [PRec.eqAt, PRec.readAt, and_assoc]
  readAt_write := by
    intro k d o h; cases k; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1 <;> rdw
  frame_write := by
    intro k d o j h hj; cases k; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1 <;> exact rd_congr _ _ _ (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by intro k d o; cases k; simp [PRec.writeAt, size_wr]

instance : PRecLaws TF.WStep.W8 where
  nw_pos := by simp [PRec.nw]
  eqAt_iff := by intro k d o; cases k; simp [PRec.eqAt, PRec.readAt, and_assoc]
  readAt_write := by
    intro k d o h; cases k; simp only [PRec.nw] at h
    simp only [PRec.readAt, PRec.writeAt]; congr 1 <;> rdw
  frame_write := by
    intro k d o j h hj; cases k; simp only [PRec.nw] at h hj
    simp only [PRec.writeAt]; gout
  readAt_congr := by
    intro d d' o h; simp only [PRec.nw] at h
    simp only [PRec.readAt]; congr 1 <;> exact rd_congr _ _ _ (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by intro k d o; cases k; simp [PRec.writeAt, size_wr]

section prod
variable {B : Type} [PRec B] [PRecLaws B]
private theorem pr_nw : PRec.nw (TF.WStep.W8 × B) = 8 + PRec.nw B := rfl
private theorem pr_read (d : ByteArray) (o : Nat) : PRec.readAt (K := TF.WStep.W8 × B) d o =
    (PRec.readAt (K := TF.WStep.W8) d o, PRec.readAt (K := B) d (o + 64)) := rfl
private theorem pr_write (k : TF.WStep.W8 × B) (d : ByteArray) (o : Nat) : PRec.writeAt k d o =
    PRec.writeAt k.2 (PRec.writeAt k.1 d o) (o + 64) := rfl
private theorem pr_eq (k : TF.WStep.W8 × B) (d : ByteArray) (o : Nat) : PRec.eqAt k d o =
    (PRec.eqAt k.1 d o && PRec.eqAt k.2 d (o + 64)) := rfl
private theorem w8nw : PRec.nw TF.WStep.W8 = 8 := rfl

instance : PRecLaws (TF.WStep.W8 × B) where
  nw_pos := by rw [pr_nw]; omega
  eqAt_iff := by
    intro k d o
    rw [pr_eq, pr_read, Bool.and_eq_true, PRecLaws.eqAt_iff, PRecLaws.eqAt_iff, Prod.ext_iff]
  readAt_write := by
    intro k d o h
    rw [pr_nw] at h
    rw [pr_write, pr_read]
    refine Prod.ext ?_ ?_
    · show PRec.readAt (K := TF.WStep.W8) _ o = k.1
      rw [PRecLaws.readAt_congr (K := TF.WStep.W8) _ (PRec.writeAt k.1 d o) o ?_]
      · exact PRecLaws.readAt_write k.1 d o (by rw [w8nw]; omega)
      · intro j hj1 hj2
        rw [w8nw] at hj2
        exact PRecLaws.frame_write k.2 _ (o + 64) j (by rw [PRecLaws.size_write]; omega) (Or.inl (by omega))
    · show PRec.readAt (K := B) _ (o + 64) = k.2
      exact PRecLaws.readAt_write k.2 _ (o + 64) (by rw [PRecLaws.size_write]; omega)
  frame_write := by
    intro k d o j h hj
    rw [pr_nw] at h hj
    rw [pr_write, PRecLaws.frame_write k.2 _ (o + 64) j (by rw [PRecLaws.size_write]; omega) (by omega),
      PRecLaws.frame_write k.1 d o j (by rw [w8nw]; omega) (by rw [w8nw]; omega)]
  readAt_congr := by
    intro d d' o h
    rw [pr_nw] at h
    rw [pr_read, pr_read]
    refine Prod.ext ?_ ?_
    · exact PRecLaws.readAt_congr d d' o (fun j h1 h2 => h j h1 (by rw [w8nw] at h2; omega))
    · exact PRecLaws.readAt_congr d d' (o + 64) (fun j h1 h2 => h j (by omega) (by omega))
  size_write := by
    intro k d o
    rw [pr_write, PRecLaws.size_write, PRecLaws.size_write]
end prod

/-! ## The table -/

theorem get!_oob (t : ByteArray) (i : Nat) (h : t.size ≤ i) : t.get! i = 0 := by
  rw [get!_eq, getElem!_neg t i (by omega)]; rfl

theorem get!_append_zero (a : ByteArray) (ha : ∀ i, a.get! i = 0) (i : Nat) : (a ++ a).get! i = 0 := by
  by_cases h : i < (a ++ a).size
  · rw [get!_eq, getElem!_pos (a ++ a) i h]
    by_cases h1 : i < a.size
    · rw [getElem_append_left h1, ← getElem!_pos a i h1, ← get!_eq, ha]
    · have h2 : i - a.size < a.size := by rw [size_append] at h; omega
      rw [getElem_append_right (by omega), ← getElem!_pos a (i - a.size) h2, ← get!_eq, ha]
  · exact get!_oob _ _ (by omega)

theorem zeros_spec (n : Nat) : (zeros n).size = n ∧ ∀ i, (zeros n).get! i = 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [zeros]
    split
    · split
      · rename_i h0; subst h0; exact ⟨rfl, fun i => get!_oob _ _ (by simp)⟩
      · rename_i h0
        have : n = 1 := by omega
        subst this
        refine ⟨by simp, fun i => ?_⟩
        rw [get!_eq, getElem!_push]
        split <;> simp_all [getElem!_neg] <;> rfl
    · rename_i h
      obtain ⟨hs, hz⟩ := ih (n / 2) (by omega)
      have hb : ∀ i, (zeros (n / 2) ++ zeros (n / 2)).get! i = 0 := get!_append_zero _ hz
      have hbs : (zeros (n / 2) ++ zeros (n / 2)).size = n / 2 + n / 2 := by rw [size_append, hs]
      split
      · refine ⟨by rw [size_push, hbs]; omega, fun i => ?_⟩
        rw [get!_eq, getElem!_push]
        split
        · rfl
        · rw [← get!_eq, hb]
      · exact ⟨by rw [hbs]; omega, hb⟩

/-- The table is well formed: the arrays are as long as the capacity says. -/
def Tbl.WF (K : Type) [PRec K] (t : Tbl) : Prop :=
  0 < t.cap ∧ t.data.size = t.cap * (8 * PRec.nw K) ∧ t.used.size = t.cap

/-- `k` is held by an occupied slot of the arrays. -/
def AMem (K : Type) [PRec K] (cap : Nat) (d u : ByteArray) (k : K) : Prop :=
  ∃ i, i < cap ∧ u.get! i ≠ 0 ∧ PRec.readAt (K := K) d (i * (8 * PRec.nw K)) = k

def Tbl.Mem (K : Type) [PRec K] (t : Tbl) (k : K) : Prop := AMem K t.cap t.data t.used k

section table
variable {K : Type} [PRec K] [PRecLaws K]

theorem slot_disj (R m j : Nat) (h : m ≠ j) : m * R + R ≤ j * R ∨ j * R + R ≤ m * R := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · left; have := Nat.mul_le_mul_right R (show m + 1 ≤ j by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this
  · right; have := Nat.mul_le_mul_right R (show j + 1 ≤ m by omega); rw [Nat.add_mul, Nat.one_mul] at this; exact this

theorem set1_get (u : ByteArray) (j m : Nat) (h : j < u.size) :
    (u.set! j 1).get! m = if j = m then 1 else u.get! m := by
  rw [get!_eq, getElem!_set! _ _ _ _ h, get!_eq]

/-- Writing `k` into a free slot of a well-sized pair of arrays adds exactly `k`. -/
theorem amem_place {cap : Nat} {d u : ByteArray} (hd : d.size = cap * (8 * PRec.nw K)) (hu : u.size = cap)
    {j : Nat} (hj : j < cap) (hfree : u.get! j = 0) (k : K) (x : K) :
    AMem K cap (PRec.writeAt k d (j * (8 * PRec.nw K))) (u.set! j 1) x ↔ AMem K cap d u x ∨ x = k := by
  have hR := PRecLaws.nw_pos (K := K)
  have hjd : j * (8 * PRec.nw K) + 8 * PRec.nw K ≤ d.size := by
    have := Nat.mul_le_mul_right (8 * PRec.nw K) (show j + 1 ≤ cap by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have frame : ∀ m, m ≠ j → PRec.readAt (K := K) (PRec.writeAt k d (j * (8 * PRec.nw K))) (m * (8 * PRec.nw K)) =
      PRec.readAt (K := K) d (m * (8 * PRec.nw K)) := by
    intro m hmj
    have hd2 := slot_disj (8 * PRec.nw K) m j hmj
    exact PRecLaws.readAt_congr _ _ _ (fun j' h1 h2 => PRecLaws.frame_write k d _ j' hjd (by omega))
  constructor
  · rintro ⟨m, hm, hum, hr⟩
    by_cases hmj : m = j
    · subst hmj
      right; rw [← hr]; exact PRecLaws.readAt_write k d _ hjd
    · left
      rw [set1_get u j m (by omega), if_neg (fun h => hmj h.symm)] at hum
      exact ⟨m, hm, hum, by rw [← frame m hmj]; exact hr⟩
  · rintro (⟨m, hm, hum, hr⟩ | rfl)
    · have hmj : m ≠ j := by rintro rfl; exact hum hfree
      refine ⟨m, hm, ?_, by rw [frame m hmj]; exact hr⟩
      rw [set1_get u j m (by omega), if_neg (fun h => hmj h.symm)]; exact hum
    · exact ⟨j, hj, by rw [set1_get u j j (by omega), if_pos rfl]; decide, PRecLaws.readAt_write x d _ hjd⟩

theorem slotOf_lt (h : UInt64) (cap : Nat) (hc : 0 < cap) : slotOf h cap < cap :=
  Nat.lt_of_le_of_lt (Nat.and_le_right) (by omega)

theorem freeSlot_spec (used : ByteArray) (cap : Nat) (hc : 0 < cap) :
    ∀ f j m, j < cap → freeSlot used (cap - 1) f j = some m → m < cap ∧ used.get! m = 0 := by
  intro f
  induction f with
  | zero => intro j m _ h; simp [freeSlot] at h
  | succ f ih =>
    intro j m hj h
    simp only [freeSlot] at h
    split at h
    · rename_i h0; cases h; exact ⟨hj, by simpa using h0⟩
    · exact ih _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by omega)) h

theorem probe_spec (k : K) (data used : ByteArray) (cap : Nat) (hc : 0 < cap) :
    ∀ f i j b, i < cap → probe k data used (8 * PRec.nw K) (cap - 1) f i = some (j, b) →
      j < cap ∧ (b = true → used.get! j = 0) ∧
      (b = false → used.get! j ≠ 0 ∧ PRec.eqAt k data (j * (8 * PRec.nw K)) = true) := by
  intro f
  induction f with
  | zero => intro i j b _ h; simp [probe] at h
  | succ f ih =>
    intro i j b hi h
    simp only [probe] at h
    split at h
    · rename_i h0; cases h; exact ⟨hi, fun _ => by simpa using h0, fun hb => by simp at hb⟩
    · rename_i h0
      split at h
      · rename_i h1; cases h; exact ⟨hi, fun hb => by simp at hb, fun _ => ⟨by simpa using h0, h1⟩⟩
      · exact ih _ _ _ (Nat.lt_of_le_of_lt Nat.and_le_right (by omega)) h

/-- Rehashing the first `n` old slots adds exactly their keys. -/
theorem growGo_spec (old : Tbl) (cap' : Nat) (hc : 0 < cap') :
    ∀ n d u d' u', d.size = cap' * (8 * PRec.nw K) → u.size = cap' →
      growGo K old (8 * PRec.nw K) cap' n d u = some (d', u') →
      d'.size = cap' * (8 * PRec.nw K) ∧ u'.size = cap' ∧
      ∀ x, AMem K cap' d' u' x ↔ AMem K cap' d u x ∨
        ∃ i, i < n ∧ old.used.get! i ≠ 0 ∧ PRec.readAt (K := K) old.data (i * (8 * PRec.nw K)) = x := by
  intro n
  induction n with
  | zero =>
    intro d u d' u' hd hu h
    simp only [growGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hd, hu, fun x => by simp⟩
  | succ n ih =>
    intro d u d' u' hd hu h
    simp only [growGo] at h
    split at h
    · rename_i h0
      obtain ⟨a, b, c⟩ := ih d u d' u' hd hu h
      refine ⟨a, b, fun x => (c x).trans ?_⟩
      constructor
      · rintro (h1 | ⟨i, hi, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨i, by omega, h2⟩
      · rintro (h1 | ⟨i, hi, h2, h3⟩)
        · exact Or.inl h1
        · have : i ≠ n := by rintro rfl; exact h2 (by simpa using h0)
          exact Or.inr ⟨i, by omega, h2, h3⟩
    · rename_i h0
      split at h
      · cases h
      · rename_i j hfs
        obtain ⟨hjc, hjf⟩ := freeSlot_spec u cap' hc _ _ _ (slotOf_lt _ _ hc) hfs
        have hR := PRecLaws.nw_pos (K := K)
        have hd1 : (PRec.writeAt (PRec.readAt (K := K) old.data (n * (8 * PRec.nw K))) d (j * (8 * PRec.nw K))).size =
            cap' * (8 * PRec.nw K) := by rw [PRecLaws.size_write]; exact hd
        obtain ⟨a, b, c⟩ := ih _ _ d' u' hd1 (by rw [size_set!]; exact hu) h
        refine ⟨a, b, fun x => (c x).trans ?_⟩
        rw [amem_place hd hu hjc hjf]
        constructor
        · rintro ((h1 | h1) | ⟨i, hi, h2⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨n, by omega, by simpa using h0, h1.symm⟩
          · exact Or.inr ⟨i, by omega, h2⟩
        · rintro (h1 | ⟨i, hi, h2, h3⟩)
          · exact Or.inl (Or.inl h1)
          · by_cases hin : i = n
            · subst hin; exact Or.inl (Or.inr h3.symm)
            · exact Or.inr ⟨i, by omega, h2, h3⟩

theorem grow_spec (t : Tbl) (hw : Tbl.WF K t) (t1 : Tbl) (h : Tbl.grow (K := K) t = some t1) :
    Tbl.WF K t1 ∧ ∀ x, Tbl.Mem K t1 x ↔ Tbl.Mem K t x := by
  obtain ⟨hc, hd, hu⟩ := hw
  simp only [Tbl.grow] at h
  split at h
  · cases h
  · rename_i d u hg
    cases h
    obtain ⟨a, b, c⟩ := growGo_spec t (t.cap * 2) (by omega) t.cap _ _ d u
      (by rw [(zeros_spec _).1]) (by rw [(zeros_spec _).1]) hg
    refine ⟨⟨by simp; omega, a, b⟩, fun x => ?_⟩
    simp only [Tbl.Mem]
    rw [c x]
    have hz : ¬ AMem K (t.cap * 2) (zeros (t.cap * 2 * (8 * PRec.nw K))) (zeros (t.cap * 2)) x := by
      rintro ⟨i, _, h1, _⟩; exact h1 ((zeros_spec _).2 i)
    constructor
    · rintro (h1 | ⟨i, hi, h2, h3⟩)
      · exact absurd h1 hz
      · exact ⟨i, hi, h2, h3⟩
    · rintro ⟨i, hi, h2, h3⟩; exact Or.inr ⟨i, hi, h2, h3⟩

theorem place_spec (t : Tbl) (hw : Tbl.WF K t) (k : K) (t' : Tbl) (b : Bool)
    (h : Tbl.place t k = some (t', b)) :
    Tbl.WF K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (¬ Tbl.Mem K t k → b = true) := by
  obtain ⟨hc, hd, hu⟩ := hw
  simp only [Tbl.place] at h
  rcases hp : probe k t.data t.used (8 * PRec.nw K) (t.cap - 1) t.cap (slotOf (PRec.hash k) t.cap) with _ | ⟨i, bb⟩
  · rw [hp] at h; cases h
  · obtain ⟨hic, hfree, hfound⟩ := probe_spec k t.data t.used t.cap hc _ _ _ _ (slotOf_lt _ _ hc) hp
    cases bb
    · obtain ⟨hocc, heq⟩ := hfound rfl
      rw [hp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hk : Tbl.Mem K t k := ⟨i, hic, hocc, (PRecLaws.eqAt_iff _ _ _).1 heq⟩
      exact ⟨⟨hc, hd, hu⟩, fun x => ⟨fun hx => Or.inl hx, fun hx => hx.elim id (fun e => e ▸ hk)⟩,
        fun hn => absurd hk hn⟩
    · have hf := hfree rfl
      rw [hp] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨⟨hc, by simp only [PRecLaws.size_write]; exact hd, by simp only [size_set!]; exact hu⟩, fun x => ?_,
        fun _ => rfl⟩
      exact amem_place hd hu hic hf k x

theorem insert_spec (t : Tbl) (hw : Tbl.WF K t) (k : K) (t' : Tbl) (b : Bool)
    (h : Tbl.insert t k = some (t', b)) :
    Tbl.WF K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (¬ Tbl.Mem K t k → b = true) := by
  simp only [Tbl.insert] at h
  rcases hg : (if (t.count + 1) * 2 > t.cap then Tbl.grow (K := K) t else some t) with _ | t1
  · rw [hg] at h; cases h
  · rw [hg] at h
    have : ∃ t1 : Tbl, Tbl.WF K t1 ∧ (∀ x, Tbl.Mem K t1 x ↔ Tbl.Mem K t x) ∧ Tbl.place t1 k = some (t', b) := by
      by_cases hcnt : (t.count + 1) * 2 > t.cap
      · rw [if_pos hcnt] at hg
        obtain ⟨w1, m1⟩ := grow_spec t hw t1 hg
        exact ⟨t1, w1, m1, h⟩
      · rw [if_neg hcnt] at hg
        cases hg; exact ⟨t, hw, fun _ => Iff.rfl, h⟩
    obtain ⟨t2, w2, m2, hp⟩ := this
    obtain ⟨a, b', c⟩ := place_spec t2 w2 k t' b hp
    exact ⟨a, fun x => (b' x).trans (by rw [m2 x]), fun hn => c (fun hm => hn ((m2 k).1 hm))⟩

theorem empty_wf (cap0 : Nat) (h0 : 0 < cap0) : Tbl.WF K (Tbl.empty (8 * PRec.nw K) cap0) :=
  ⟨h0, (zeros_spec _).1, (zeros_spec _).1⟩

theorem not_mem_empty (cap0 : Nat) (x : K) : ¬ Tbl.Mem K (Tbl.empty (8 * PRec.nw K) cap0) x := by
  rintro ⟨i, _, h1, _⟩; exact h1 ((zeros_spec _).2 i)

end table

/-! ## The table, and the 64-shard array of tables, as visited sets -/

open TF.PLoopProof

/-- Insert into a well-formed table, keeping the well-formedness. -/
def insertWF (K : Type) [PRec K] [PRecLaws K] (s : {t : Tbl // Tbl.WF K t}) (k : K) :
    Option ({t : Tbl // Tbl.WF K t} × Bool) :=
  match hI : Tbl.insert s.1 k with
  | none => none
  | some (t', b) => some (⟨t', (insert_spec s.1 s.2 k t' b hI).1⟩, b)

theorem insertWF_spec {K : Type} [PRec K] [PRecLaws K] (s : {t : Tbl // Tbl.WF K t}) (k : K) (s' : {t : Tbl // Tbl.WF K t})
    (b : Bool) (h : insertWF K s k = some (s', b)) : Tbl.insert s.1 k = some (s'.1, b) := by
  unfold insertWF at h
  split at h
  · cases h
  · rename_i t' b' hI
    cases h
    exact hI

/-- One table is a visited set. -/
def tblVSet (K : Type) [PRec K] [PRecLaws K] (cap0 : Nat) (h0 : 0 < cap0) : VSet {t : Tbl // Tbl.WF K t} K where
  empty := ⟨Tbl.empty (8 * PRec.nw K) cap0, empty_wf cap0 h0⟩
  Mem s k := Tbl.Mem K s.1 k
  insert := insertWF K
  not_mem_empty := fun k => not_mem_empty cap0 k
  mem_insert := by
    intro s k s' b j h
    exact (insert_spec s.1 s.2 k s'.1 b (insertWF_spec s k s' b h)).2.1 j
  new_of_not_mem := by
    intro s k s' b h hn
    exact (insert_spec s.1 s.2 k s'.1 b (insertWF_spec s k s' b h)).2.2 hn

/-- The array of `nSh` tables, each well formed; a key lives in the table `shardOf` names. -/
def ShardArr (K : Type) [PRec K] (nSh : Nat) : Type :=
  {a : Array Tbl // a.size = nSh ∧ ∀ i, i < nSh → Tbl.WF K a[i]!}

theorem shardOf_lt {K : Type} [PRec K] (nSh : Nat) (h : 0 < nSh) (k : K) : shardOf nSh k < nSh :=
  Nat.mod_lt _ h

theorem setWF {K : Type} [PRec K] {nSh : Nat} (s : ShardArr K nSh) (i : Nat) (t : {t : Tbl // Tbl.WF K t}) :
    (s.1.set! i t.1).size = nSh ∧ ∀ m, m < nSh → Tbl.WF K (s.1.set! i t.1)[m]! := by
  refine ⟨by rw [Array.size_set!]; exact s.2.1, fun m hm => ?_⟩
  by_cases hmk : i = m
  · subst hmk
    rw [Array.getElem!_set!_self _ _ _ (by rw [s.2.1]; exact hm)]; exact t.2
  · rw [Array.getElem!_set!_ne _ _ _ _ hmk]; exact s.2.2 m hm

def shardInsert (K : Type) [PRec K] [PRecLaws K] (nSh : Nat) (h : 0 < nSh) (s : ShardArr K nSh) (k : K) :
    Option (ShardArr K nSh × Bool) :=
  (insertWF K ⟨s.1[shardOf nSh k]!, s.2.2 _ (shardOf_lt nSh h k)⟩ k).bind fun p =>
    some (⟨s.1.set! (shardOf nSh k) p.1.1, setWF s _ p.1⟩, p.2)

theorem shardInsert_spec {K : Type} [PRec K] [PRecLaws K] {nSh : Nat} (h : 0 < nSh) (s s' : ShardArr K nSh) (k : K)
    (b : Bool) (hI : shardInsert K nSh h s k = some (s', b)) :
    ∃ t' : {t : Tbl // Tbl.WF K t}, Tbl.insert s.1[shardOf nSh k]! k = some (t'.1, b) ∧
      s'.1 = s.1.set! (shardOf nSh k) t'.1 := by
  unfold shardInsert at hI
  obtain ⟨p, hp, hq⟩ := Option.bind_eq_some_iff.mp hI
  obtain ⟨t', b'⟩ := p
  simp only [Option.some.injEq, Prod.mk.injEq] at hq
  obtain ⟨rfl, rfl⟩ := hq
  exact ⟨t', insertWF_spec _ _ _ _ hp, rfl⟩

/-- The 64-shard partition is a visited set: membership is membership in the shard of the key. -/
def shardVSet (K : Type) [PRec K] [PRecLaws K] (nSh cap0 : Nat) (h : 0 < nSh) (h0 : 0 < cap0) :
    VSet (ShardArr K nSh) K where
  empty := ⟨Array.replicate nSh (Tbl.empty (8 * PRec.nw K) cap0), by
    refine ⟨Array.size_replicate .., fun i hi => ?_⟩
    rw [getElem!_pos _ _ (by rw [Array.size_replicate]; exact hi), Array.getElem_replicate]
    exact empty_wf cap0 h0⟩
  Mem s k := Tbl.Mem K s.1[shardOf nSh k]! k
  insert := shardInsert K nSh h
  not_mem_empty := by
    intro k
    show ¬ Tbl.Mem K (Array.replicate nSh (Tbl.empty (8 * PRec.nw K) cap0))[shardOf nSh k]! k
    rw [getElem!_pos _ _ (by rw [Array.size_replicate]; exact shardOf_lt nSh h k), Array.getElem_replicate]
    exact not_mem_empty cap0 k
  mem_insert := by
    intro s k s' b j hI
    obtain ⟨t', hT, hs'⟩ := shardInsert_spec h s s' k b hI
    have hs := insert_spec _ (s.2.2 _ (shardOf_lt nSh h k)) k t'.1 b hT
    show Tbl.Mem K s'.1[shardOf nSh j]! j ↔ Tbl.Mem K s.1[shardOf nSh j]! j ∨ j = k
    rw [hs']
    by_cases hjk : shardOf nSh k = shardOf nSh j
    · rw [← hjk, Array.getElem!_set!_self _ _ _ (by rw [s.2.1]; exact shardOf_lt nSh h k)]
      exact hs.2.1 j
    · rw [Array.getElem!_set!_ne _ _ _ _ hjk]
      exact ⟨Or.inl, fun h1 => h1.elim id (fun e => absurd (by rw [e]) hjk)⟩
  new_of_not_mem := by
    intro s k s' b hI hn
    obtain ⟨t', hT, _⟩ := shardInsert_spec h s s' k b hI
    exact (insert_spec _ (s.2.2 _ (shardOf_lt nSh h k)) k t'.1 b hT).2.2 hn

end TF.PLoop
