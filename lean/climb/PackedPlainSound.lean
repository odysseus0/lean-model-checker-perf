import PackedPlain
import PackedLoopTable
import PetersonRefine

/-! # End-to-end soundness of `PackedPlain`

Proves `packedplain_sound`: directly over the executable batched BFS driver `runPackedPlain`
called by `PackedPlain.main`, connecting its `ByteArray` frontier/batch buffers (`U64Buf`),
branchless successor expansion (`expandBatch`), read-ahead pass (`prefetchBatch`), and hash-table
insertion (`insertBatch`) into `TF.PLoop.Tbl` with the plain Peterson filter lock model
(`petersonSys N`, `mutex`) from `PetersonRefine.lean` via `TF.PLoopProof.Impl.of_equiv` and
`TF.PLoopProof.batch_inv` / `sound_of_inv`. -/

/-- Transport an `Impl` along extensionally equivalent `step'` and `chk'` (reused from
`lean/proved/PackedDriverProof.lean`). -/
def TF.PLoopProof.Impl.of_equiv {σ K : Type} {sys : TF.PLoopProof.Sys σ}
    {step step' : K → List K} {chk chk' : K → Bool} {good : σ → Prop}
    (I : TF.PLoopProof.Impl sys step chk good)
    (hstep : ∀ k k', k' ∈ step' k ↔ k' ∈ step k)
    (hchk : ∀ k, chk' k = chk k) : TF.PLoopProof.Impl sys step' chk' good where
  R := I.R
  step_fwd s k hR hc k' hk' := I.step_fwd s k hR (by rw [← hchk k]; exact hc) k' ((hstep k k').mp hk')
  step_bwd s k hR hc t ht := by
    obtain ⟨k', hk', hRt⟩ := I.step_bwd s k hR (by rw [← hchk k]; exact hc) t ht
    exact ⟨k', (hstep k k').mpr hk', hRt⟩
  chk_spec s k hR hc := I.chk_spec s k hR (by rw [← hchk k]; exact hc)

namespace PackedPlainSound

open TF.PLoopProof

/-! ## 1. `U64Buf` / `ByteArray` slice abstraction -/

/-- Element `m` of a little-endian `UInt64` byte buffer, decoded as `PackedState`. -/
def bufElem (bytes : ByteArray) (m : Nat) : PackedState :=
  ⟨TF.PLoop.rd bytes (m * 8)⟩

/-- Slice `[lo, hi)` of a little-endian `UInt64` byte buffer as a list of `PackedState`. -/
def bufSlice (bytes : ByteArray) (lo hi : Nat) : List PackedState :=
  (List.range (hi - lo)).map fun d => bufElem bytes (lo + d)

theorem bufSlice_empty (bytes : ByteArray) (lo hi : Nat) (h : hi ≤ lo) :
    bufSlice bytes lo hi = [] := by
  unfold bufSlice
  rw [Nat.sub_eq_zero_of_le h]
  rfl

theorem bufSlice_cons (bytes : ByteArray) (lo hi : Nat) (h : lo < hi) :
    bufSlice bytes lo hi = bufElem bytes lo :: bufSlice bytes (lo + 1) hi := by
  unfold bufSlice
  have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  show bufElem bytes (lo + (d + 1)) = bufElem bytes (lo + 1 + d)
  rw [Nat.add_assoc, Nat.add_comm d 1, ← Nat.add_assoc]

theorem bufSlice_append (bytes : ByteArray) (lo mid hi : Nat) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    bufSlice bytes lo hi = bufSlice bytes lo mid ++ bufSlice bytes mid hi := by
  suffices ∀ (k : Nat) (lo : Nat), mid - lo = k → lo ≤ mid →
      bufSlice bytes lo hi = bufSlice bytes lo mid ++ bufSlice bytes mid hi from
    this (mid - lo) lo rfl h1
  intro k
  induction k with
  | zero =>
    intro lo h0 hle
    have hEq : lo = mid := by omega
    subst hEq
    rw [bufSlice_empty bytes lo lo (Nat.le_refl _), List.nil_append]
  | succ k ih =>
    intro lo hk hle
    have hlt1 : lo < mid := by omega
    have hlt2 : lo < hi := by omega
    rw [bufSlice_cons bytes lo hi hlt2, bufSlice_cons bytes lo mid hlt1, List.cons_append]
    congr 1
    exact ih (lo + 1) (by omega) (by omega)

theorem bufSlice_snoc (bytes : ByteArray) (lo hi : Nat) (h : lo ≤ hi) :
    bufSlice bytes lo (hi + 1) = bufSlice bytes lo hi ++ [bufElem bytes hi] := by
  rw [bufSlice_append bytes lo hi (hi + 1) h (by omega)]
  rw [bufSlice_cons bytes hi (hi + 1) (by omega), bufSlice_empty bytes (hi + 1) (hi + 1) (Nat.le_refl _)]

private theorem shiftLeft3_toNat {cap j : USize}
    (hcap : cap.toNat * 8 ≤ 2 ^ 32) (hj : j < cap) :
    (j <<< 3).toNat = j.toNat * 8 := by
  have hj' : j.toNat < cap.toNat := USize.lt_iff_toNat_lt.mp hj
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  exact Lean.Runtime.Big.BigNat.shiftLeft_toNat j (by omega)

theorem bufElem_ugetUInt64LE {bytes : ByteArray} {cap j : USize}
    (hsz : cap.toNat * 8 ≤ bytes.size) (hcap : cap.toNat * 8 ≤ 2 ^ 32) (hj : j < cap) :
    (⟨bytes.ugetUInt64LE (j <<< 3) (bufOff hsz hcap hj)⟩ : PackedState) = bufElem bytes j.toNat := by
  unfold bufElem
  congr 1
  rw [TF.PLoop.ugetUInt64LE_eq_rd, shiftLeft3_toNat hcap hj]

theorem bufElem_usetUInt64LE_same {bytes : ByteArray} {cap j : USize}
    (hsz : cap.toNat * 8 ≤ bytes.size) (hcap : cap.toNat * 8 ≤ 2 ^ 32) (hj : j < cap) (v : PackedState) :
    bufElem (bytes.usetUInt64LE (j <<< 3) v.bits (bufOff hsz hcap hj)) j.toNat = v := by
  cases v with | mk b =>
  unfold bufElem
  congr 1
  have hsh : (j <<< 3).toNat = j.toNat * 8 := shiftLeft3_toNat hcap hj
  have hj' : j.toNat < cap.toNat := USize.lt_iff_toNat_lt.mp hj
  rw [TF.PLoop.usetUInt64LE_eq_wr, hsh]
  exact TF.PLoop.rd_wr_same bytes (j.toNat * 8) b (by omega)

theorem bufElem_usetUInt64LE_ne {bytes : ByteArray} {cap j : USize}
    (hsz : cap.toNat * 8 ≤ bytes.size) (hcap : cap.toNat * 8 ≤ 2 ^ 32) (hj : j < cap) (v : PackedState)
    {m : Nat} (hne : m ≠ j.toNat) :
    bufElem (bytes.usetUInt64LE (j <<< 3) v.bits (bufOff hsz hcap hj)) m = bufElem bytes m := by
  unfold bufElem
  apply congrArg PackedState.mk
  have hsh : (j <<< 3).toNat = j.toNat * 8 := shiftLeft3_toNat hcap hj
  have hj' : j.toNat < cap.toNat := USize.lt_iff_toNat_lt.mp hj
  rw [TF.PLoop.usetUInt64LE_eq_wr, hsh]
  exact TF.PLoop.rd_wr_ne bytes (j.toNat * 8) (m * 8) v.bits (by omega) (by omega)

theorem bufSlice_usetUInt64LE_ge {bytes : ByteArray} {cap j : USize}
    (hsz : cap.toNat * 8 ≤ bytes.size) (hcap : cap.toNat * 8 ≤ 2 ^ 32) (hj : j < cap) (v : PackedState)
    {lo hi : Nat} (hge : hi ≤ j.toNat) :
    bufSlice (bytes.usetUInt64LE (j <<< 3) v.bits (bufOff hsz hcap hj)) lo hi = bufSlice bytes lo hi := by
  unfold bufSlice
  apply List.map_congr_left
  intro d hd
  have hdlt : d < hi - lo := List.mem_range.mp hd
  exact bufElem_usetUInt64LE_ne hsz hcap hj v (by omega)

theorem bufSlice_usetUInt64LE_push {bytes : ByteArray} {cap len : USize}
    (hsz : cap.toNat * 8 ≤ bytes.size) (hcap : cap.toNat * 8 ≤ 2 ^ 32) (hlen : len < cap) (v : PackedState) :
    bufSlice (bytes.usetUInt64LE (len <<< 3) v.bits (bufOff hsz hcap hlen)) 0 (len + 1).toNat =
      bufSlice bytes 0 len.toNat ++ [v] := by
  rw [usize_add_one_toNat hlen, bufSlice_snoc _ 0 len.toNat (Nat.zero_le _)]
  rw [bufSlice_usetUInt64LE_ge hsz hcap hlen v (Nat.le_refl _)]
  rw [bufElem_usetUInt64LE_same hsz hcap hlen v]

private theorem get!_append_left (a b : ByteArray) (i : Nat) (hi : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  have hab : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [TF.PLoop.get!_eq, getElem!_pos (a ++ b) i hab, ByteArray.getElem_append_left hi,
      ← getElem!_pos a i hi, ← TF.PLoop.get!_eq]

theorem growAndPush_spec {bytes : ByteArray} {cap len : USize} {v : PackedState} {g : U64Buf}
    (hsz : cap.toNat * 8 ≤ bytes.size) (hlen : len ≤ cap)
    (hg : growAndPush bytes cap len v = some g) :
    bufSlice g.bytes 0 g.len.toNat = bufSlice bytes 0 len.toNat ++ [v] := by
  unfold growAndPush at hg
  dsimp only at hg
  let newCapNat := if cap.toNat == 0 then 1 else cap.toNat * 2
  by_cases h : newCapNat * 8 ≤ (bytes ++ bytes).size ∧ newCapNat * 8 ≤ 2 ^ 32 ∧ len.toNat < newCapNat
  · have hlt : newCapNat < USize.size := by have := USize.le_size; omega
    let cap2 : USize := USize.ofNat newCapNat
    have hcap2Nat : cap2.toNat = newCapNat := USize.toNat_ofNat_of_lt' hlt
    have hsz2 : cap2.toNat * 8 ≤ (bytes ++ bytes).size := by rw [hcap2Nat]; exact h.1
    have hcap2 : cap2.toNat * 8 ≤ 2 ^ 32 := by rw [hcap2Nat]; exact h.2.1
    have hlen2 : len < cap2 := USize.lt_iff_toNat_lt.mpr (by rw [hcap2Nat]; exact h.2.2)
    have hpos : (if h : newCapNat * 8 ≤ (bytes ++ bytes).size ∧ newCapNat * 8 ≤ 2 ^ 32 ∧ len.toNat < newCapNat then
        some { bytes := (bytes ++ bytes).usetUInt64LE (len <<< 3) v.bits (bufOff hsz2 hcap2 hlen2),
               cap := cap2, len := len + 1,
               hsz := by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hsz2,
               hcap := hcap2,
               hlen := usize_add_one_le hlen2 }
        else none) = some g := hg
    rw [dite_eq_left_of_eq_true (eq_true h)] at hpos
    have hgEq := Option.some.inj hpos
    rw [← hgEq]
    dsimp only
    rw [bufSlice_usetUInt64LE_push hsz2 hcap2 hlen2 v]
    congr 1
    unfold bufSlice
    apply List.map_congr_left
    intro d hd
    have hdlt : d < len.toNat := by simpa using List.mem_range.mp hd
    have hle : len.toNat ≤ cap.toNat := USize.le_iff_toNat_le.mp hlen
    unfold bufElem
    apply congrArg PackedState.mk
    apply TF.PLoop.rd_congr
    intro j hj1 hj2
    exact get!_append_left bytes bytes j (by omega)
  · rw [dite_eq_right_of_eq_false (eq_false h)] at hg
    cases hg

/-! ## 2. Equivalence between `PackedPlain`'s step/check and `PetersonRefine` (`succsP` / `chkP`) -/

def plainStepProc (n : UInt64) (s : PackedState) (i : UInt64) : Option PackedState :=
  let pc := s.pc i
  let l := s.level i
  let blocked := pc == 2 && conflictP n s i l 0 && s.victim n l == i
  let t : PackedState :=
    if pc == 0 then (s.setLevel i 1).setPc i 1
    else if pc == 1 then (s.setVictim n l i).setPc i 2
    else if pc == 2 then
      if l == n - 1 then s.setPc i 3 else (s.setLevel i (l + 1)).setPc i 1
    else (s.setLevel i 0).setPc i 0
  if blocked then none else some t

def plainSuccsGo (n : UInt64) (s : PackedState) (i : UInt64) : List PackedState :=
  if _h : i < n then
    match plainStepProc n s i with
    | some t => t :: plainSuccsGo n s (i + 1)
    | none => plainSuccsGo n s (i + 1)
  else []
termination_by n.toNat - i.toNat
decreasing_by
  all_goals
    have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp _h
    have hsz : n.toNat < 2 ^ 64 := n.toBitVec.isLt
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    omega

def plainSuccs (n : UInt64) (s : PackedState) : List PackedState :=
  plainSuccsGo n s 0

def plainChk (n : UInt64) (s : PackedState) : Bool :=
  !(critCountP n s 0 0 > 1)

private theorem toUInt64_toNat_of_lt {k : Nat} (hk : k < 2 ^ 64) :
    k.toUInt64.toNat = k := by
  simp [Nat.toUInt64, Nat.mod_eq_of_lt hk]

private theorem toUInt64_lt_iff {k N : Nat} (hk : k < 2 ^ 64) (hN : N < 2 ^ 64) :
    k.toUInt64 < N.toUInt64 ↔ k < N := by
  rw [UInt64.lt_iff_toNat_lt, toUInt64_toNat_of_lt hk, toUInt64_toNat_of_lt hN]

private theorem toUInt64_add_one {k : Nat} (hk : k + 1 < 2 ^ 64) :
    k.toUInt64 + 1 = (k + 1).toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_one,
      toUInt64_toNat_of_lt (by omega), toUInt64_toNat_of_lt hk,
      Nat.mod_eq_of_lt hk]

private theorem conflictP_eq_conflictWLoop (N : Nat) (hN : N < 2 ^ 64)
    (s : PackedState) (i l : UInt64) :
    ∀ (k : Nat), k ≤ N →
      conflictP N.toUInt64 s i l k.toUInt64 = conflictWLoop N s.bits i l k := by
  intro k
  induction hrem : N - k generalizing k with
  | zero =>
    intro hk
    have hge : ¬ (k < N) := by omega
    have hgeU : ¬ (k.toUInt64 < N.toUInt64) := by
      rw [toUInt64_lt_iff (by omega) hN]; exact hge
    rw [conflictP, conflictWLoop]
    simp [hge, hgeU]
  | succ rem ih =>
    intro hk
    have hlt : k < N := by omega
    have hltU : k.toUInt64 < N.toUInt64 := (toUInt64_lt_iff (by omega) hN).mpr hlt
    rw [conflictP, conflictWLoop]
    simp only [hlt, hltU, dite_true]
    have hrec : conflictP N.toUInt64 s i l (k.toUInt64 + 1) = conflictWLoop N s.bits i l (k + 1) := by
      rw [toUInt64_add_one (by omega)]
      exact ih (k + 1) (by omega) (by omega)
    dsimp only [PackedState.level, levelW]
    by_cases hc : (k.toUInt64 != i && decide (s.bits >>> (5 * k.toUInt64 + 2) &&& 7 ≥ l)) = true
    · simp [hc]
    · simp [hc, hrec]

private theorem critCountP_eq_critCountWLoop (N : Nat) (hN : N < 2 ^ 64)
    (s : PackedState) :
    ∀ (i : Nat) (acc : UInt64), i ≤ N →
      critCountP N.toUInt64 s i.toUInt64 acc = critCountWLoop N s.bits i acc := by
  intro i
  induction hrem : N - i generalizing i with
  | zero =>
    intro acc hi
    have hge : ¬ (i < N) := by omega
    have hgeU : ¬ (i.toUInt64 < N.toUInt64) := by
      rw [toUInt64_lt_iff (by omega) hN]; exact hge
    rw [critCountP, critCountWLoop]
    simp [hge, hgeU]
  | succ rem ih =>
    intro acc hi
    have hlt : i < N := by omega
    have hltU : i.toUInt64 < N.toUInt64 := (toUInt64_lt_iff (by omega) hN).mpr hlt
    rw [critCountP, critCountWLoop]
    simp only [hlt, hltU, dite_true]
    rw [toUInt64_add_one (by omega)]
    exact ih (i + 1) (by omega) _ (by omega)

private theorem plainStepProc_eq_stepProcW (N : Nat) (hN : N < 2 ^ 64)
    (s : PackedState) (i : UInt64) :
    plainStepProc N.toUInt64 s i = (stepProcW N s.bits i).map PackedState.mk := by
  unfold plainStepProc stepProcW
  have hconf : ∀ l, conflictP N.toUInt64 s i l 0 = conflictW N s.bits i l := fun l =>
    conflictP_eq_conflictWLoop N hN s i l 0 (Nat.zero_le N)
  dsimp only [PackedState.pc, PackedState.level, PackedState.victim,
    PackedState.setPc, PackedState.setLevel, PackedState.setVictim,
    pcW, levelW, victimW, setPcW, setLevelW, setVictimW]
  by_cases h0 : (s.bits >>> (5 * i) &&& 3 == 0) = true
  · have h2f : (s.bits >>> (5 * i) &&& 3 == 2) = false := by
      have heq : s.bits >>> (5 * i) &&& 3 = 0 := beq_iff_eq.mp h0
      rw [heq]; rfl
    simp [h0, h2f]
  · simp only [h0]
    by_cases h1 : (s.bits >>> (5 * i) &&& 3 == 1) = true
    · have h2f : (s.bits >>> (5 * i) &&& 3 == 2) = false := by
        have heq : s.bits >>> (5 * i) &&& 3 = 1 := beq_iff_eq.mp h1
        rw [heq]; rfl
      simp [h1, h2f]
    · simp only [h1]
      by_cases h2 : (s.bits >>> (5 * i) &&& 3 == 2) = true
      · simp only [h2, ite_true, Bool.true_and, hconf]
        by_cases hc : (conflictW N s.bits i (s.bits >>> (5 * i + 2) &&& 7) &&
            (s.bits >>> (5 * N.toUInt64 + 3 * ((s.bits >>> (5 * i + 2) &&& 7) - 1)) &&& 7 == i)) = true
        · simp [hc]
        · simp only [hc, Bool.false_eq_true, ite_false]
          by_cases hl : (s.bits >>> (5 * i + 2) &&& 7 == N.toUInt64 - 1) = true <;>
            simp [hl]
      · simp [h2]

private theorem plainSuccsGo_eq_map_succsWLoop (N : Nat) (hN : N < 2 ^ 64)
    (s : PackedState) :
    ∀ (i : Nat), i ≤ N →
      plainSuccsGo N.toUInt64 s i.toUInt64 =
        (succsWLoop N s.bits i).map PackedState.mk := by
  intro i
  induction hrem : N - i generalizing i with
  | zero =>
    intro hi
    have hge : ¬ (i < N) := by omega
    have hgeU : ¬ (i.toUInt64 < N.toUInt64) := by
      rw [toUInt64_lt_iff (by omega) hN]; exact hge
    rw [plainSuccsGo, succsWLoop]
    simp [hge, hgeU]
  | succ rem ih =>
    intro hi
    have hlt : i < N := by omega
    have hltU : i.toUInt64 < N.toUInt64 := (toUInt64_lt_iff (by omega) hN).mpr hlt
    have hrec : plainSuccsGo N.toUInt64 s (i.toUInt64 + 1) =
        (succsWLoop N s.bits (i + 1)).map PackedState.mk := by
      rw [toUInt64_add_one (by omega)]
      exact ih (i + 1) (by omega) (by omega)
    rw [plainSuccsGo, succsWLoop]
    simp only [hlt, hltU, dite_true, hrec, plainStepProc_eq_stepProcW N hN]
    cases stepProcW N s.bits i.toUInt64 <;> rfl

theorem plainSuccs_eq (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) (s : PackedState) :
    plainSuccs N.toUInt64 s = succsP N s :=
  plainSuccsGo_eq_map_succsWLoop N (by omega) s 0 (Nat.zero_le N)

theorem plainSuccs_mem_iff (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) (s k' : PackedState) :
    k' ∈ plainSuccs N.toUInt64 s ↔ k' ∈ succsP N s := by
  rw [plainSuccs_eq N hN s]

theorem plainChk_eq (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) (s : PackedState) :
    plainChk N.toUInt64 s = chkP N s := by
  unfold plainChk chkP chkW critCountW
  have hcc : critCountP N.toUInt64 s 0 0 = critCountWLoop N s.bits 0 0 :=
    critCountP_eq_critCountWLoop N (by omega) s 0 0 (Nat.zero_le N)
  rw [hcc]

/-! ## 3. `incViol` and `expandBatch` specification -/

private theorem incViol_ne_zero (v : UInt64) : incViol v ≠ 0 := by
  unfold incViol
  split
  · rename_i heq
    have hv : v = 0xFFFFFFFFFFFFFFFF := beq_iff_eq.mp heq
    rw [hv]; decide
  · rename_i hne
    have hneq : v ≠ 0xFFFFFFFFFFFFFFFF := fun h => hne (beq_iff_eq.mpr h)
    have hlt : v.toNat < 2 ^ 64 - 1 := by
      have h1 : v.toNat < 2 ^ 64 := v.toBitVec.isLt
      have h2 : v.toNat ≠ (0xFFFFFFFFFFFFFFFF : UInt64).toNat := fun h => hneq (UInt64.toNat_inj.mp h)
      have h3 : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
      omega
    intro h0
    have h0n : (v + 1).toNat = 0 := by rw [h0]; rfl
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at h0n
    omega

private theorem plainChk_eq_true_iff_not_gt (n : UInt64) (s : PackedState) :
    plainChk n s = true ↔ ¬ (critCountP n s 0 0 > 1) := by
  unfold plainChk
  simp

private theorem plainChk_eq_false_iff_gt (n : UInt64) (s : PackedState) :
    plainChk n s = false ↔ critCountP n s 0 0 > 1 := by
  unfold plainChk
  simp

theorem expandBatch_spec
    (n pcMask : UInt64)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (bCap bLimit : USize) (hbCap : bCap.toNat * 8 ≤ 2 ^ 32) :
    ∀ (m : Nat) (j : USize) (hj0 : j < fLen) (s : PackedState) (i : UInt64)
      (bBytes : ByteArray) (bLen : USize)
      (hbSz : bCap.toNat * 8 ≤ bBytes.size) (hbLen : bLen ≤ bCap) (viol : UInt64)
      (jOut : USize) (batchOut : U64Buf) (violOut : UInt64),
      (fLen.toNat - j.toNat) * (n.toNat + 1) + (n.toNat - i.toNat) = m →
      _root_.expandBatch n pcMask fBytes fLen hfSz hfCap j hj0 s i bBytes bCap bLimit bLen hbSz hbCap hbLen viol
        = .ok jOut batchOut violOut →
      j.toNat < jOut.toNat ∧
      jOut.toNat ≤ fLen.toNat ∧
      bufSlice batchOut.bytes 0 batchOut.len.toNat =
        bufSlice bBytes 0 bLen.toNat ++ plainSuccsGo n s i ++
          (bufSlice fBytes (j.toNat + 1) jOut.toNat).flatMap (plainSuccs n) ∧
      (violOut = 0 → viol = 0 ∧ ∀ x ∈ bufSlice fBytes (j.toNat + 1) jOut.toNat, plainChk n x = true) ∧
      (violOut > 0 → viol > 0 ∨ ∃ x ∈ bufSlice fBytes (j.toNat + 1) jOut.toNat, plainChk n x = false) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro j hj0 s i bBytes bLen hbSz hbLen viol jOut batchOut violOut hm h
    rw [_root_.expandBatch] at h
    split at h
    · rename_i hi
      split at h
      · rename_i hb
        have hlt : i.toNat < n.toNat := UInt64.lt_iff_toNat_lt.mp hi
        have hsz : n.toNat < 2 ^ 64 := n.toBitVec.isLt
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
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
        obtain ⟨hjlt, hjle, hbuf, hv0, hvpos⟩ :=
          ih ((fLen.toNat - j.toNat) * (n.toNat + 1) + (n.toNat - (i + 1).toNat))
            (by omega) j hj0 s (i + 1) bBytes' bLen' _ _ viol jOut batchOut violOut rfl h
        refine ⟨hjlt, hjle, ?_, hv0, hvpos⟩
        rw [hbuf]
        have hstep : plainSuccsGo n s i =
            (if blocked then [] else [t]) ++ plainSuccsGo n s (i + 1) := by
          rw [plainSuccsGo]
          simp only [hi, dite_true]
          have hsp : plainStepProc n s i = if blocked then none else some t := rfl
          rw [hsp]
          cases blocked <;> simp
        have hbuf' : bufSlice bBytes' 0 bLen'.toNat =
            bufSlice bBytes 0 bLen.toNat ++ (if blocked then [] else [t]) := by
          dsimp only [bLen', bBytes']
          cases blocked
          · simp only [Bool.false_eq_true, ite_false]
            exact bufSlice_usetUInt64LE_push hbSz hbCap hb t
          · simp only [ite_true, List.append_nil]
            exact bufSlice_usetUInt64LE_ge hbSz hbCap hb t (Nat.le_refl _)
        rw [hbuf', hstep]
        simp [List.append_assoc]
      · cases h
    · rename_i hni
      have hlt0 : j.toNat < fLen.toNat := USize.lt_iff_toNat_lt.mp hj0
      have hj1 : (j + 1).toNat = j.toNat + 1 := usize_add_one_toNat hj0
      have hnil : plainSuccsGo n s i = [] := by
        rw [plainSuccsGo]; simp [hni]
      dsimp only at h
      split at h
      · rename_i hj'
        split at h
        · let s' : PackedState := ⟨fBytes.ugetUInt64LE ((j + 1) <<< 3) (bufOff hfSz hfCap hj')⟩
          let viol' : UInt64 := if critCountP n s' 0 0 > 1 then incViol viol else viol
          have hm' : (fLen.toNat - (j + 1).toNat) * (n.toNat + 1) + (n.toNat - (0 : UInt64).toNat) < m := by
            have h0 : (0 : UInt64).toNat = 0 := rfl
            rw [hj1, h0, ← hm]
            have hsub : fLen.toNat - j.toNat = (fLen.toNat - (j.toNat + 1)) + 1 := by omega
            rw [hsub, Nat.add_mul, Nat.one_mul]
            omega
          obtain ⟨hjlt, hjle, hbuf, hv0, hvpos⟩ :=
            ih _ hm' (j + 1) hj' s' 0 bBytes bLen hbSz hbLen viol' jOut batchOut violOut rfl h
          have hs' : s' = bufElem fBytes (j.toNat + 1) := by
            rw [← hj1]; exact bufElem_ugetUInt64LE hfSz hfCap hj'
          have hcons : bufSlice fBytes (j.toNat + 1) jOut.toNat =
              s' :: bufSlice fBytes ((j + 1).toNat + 1) jOut.toNat := by
            rw [hs', ← hj1]
            exact bufSlice_cons fBytes (j + 1).toNat jOut.toNat hjlt
          refine ⟨by omega, hjle, ?_, ?_, ?_⟩
          · rw [hbuf, hnil, List.append_nil, hcons, List.flatMap_cons, List.append_assoc]
            rfl
          · intro hvOut0
            obtain ⟨hv'0, hallTail⟩ := hv0 hvOut0
            have hcrit : ¬ (critCountP n s' 0 0 > 1) ∧ viol = 0 := by
              dsimp only [viol'] at hv'0
              split at hv'0
              · exact absurd hv'0 (incViol_ne_zero viol)
              · rename_i hng; exact ⟨hng, hv'0⟩
            refine ⟨hcrit.2, fun x hx => ?_⟩
            rw [hcons, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact (plainChk_eq_true_iff_not_gt n s').mpr hcrit.1
            · exact hallTail x hx
          · intro hvOutPos
            rcases hvpos hvOutPos with hv'Pos | ⟨x, hx, hcf⟩
            · dsimp only [viol'] at hv'Pos
              split at hv'Pos
              · rename_i hgt
                exact Or.inr ⟨s', by rw [hcons]; simp, (plainChk_eq_false_iff_gt n s').mpr hgt⟩
              · exact Or.inl hv'Pos
            · exact Or.inr ⟨x, by rw [hcons]; exact List.mem_cons_of_mem _ hx, hcf⟩
        · cases h
          rw [hj1, hnil, bufSlice_empty fBytes (j.toNat + 1) (j.toNat + 1) (Nat.le_refl _)]
          exact ⟨by omega, by omega, by simp, fun hv => ⟨hv, fun _ h => by simp at h⟩, Or.inl⟩
      · cases h
        rw [hj1, hnil, bufSlice_empty fBytes (j.toNat + 1) (j.toNat + 1) (Nat.le_refl _)]
        exact ⟨by omega, by omega, by simp, fun hv => ⟨hv, fun _ h => by simp at h⟩, Or.inl⟩

/-! ## 4. `insertBatch` specification (`MergeOK`) -/

theorem insertBatch_spec (cap0 : Nat) (hcap0 : 0 < cap0)
    (bBytes : ByteArray) (bLen : USize)
    (hbSz : bLen.toNat * 8 ≤ bBytes.size) (hbCap : bLen.toNat * 8 ≤ 2 ^ 32) :
    ∀ (rem : Nat) (m : USize)
      (tData : ByteArray) (tMask tCount : USize) (tHasSent : Bool)
      (htSz : (tMask.toNat + 1) * 8 ≤ tData.size) (htCap : (tMask.toNat + 1) * 8 ≤ 2 ^ 32)
      (nBytes : ByteArray) (nCap nLen : USize)
      (hnSz : nCap.toNat * 8 ≤ nBytes.size) (hnCap : nCap.toNat * 8 ≤ 2 ^ 32)
      (hnLen : nLen ≤ nCap)
      (tableOut : TF.PLoop.Tbl) (nextOut : U64Buf),
      bLen.toNat - m.toNat = rem →
      TF.PLoop.Tbl.WF PackedState
        { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap } →
      insertBatch bBytes bLen hbSz hbCap m tData tMask tCount tHasSent htSz htCap
        nBytes nCap nLen hnSz hnCap hnLen = .ok tableOut nextOut →
      ∃ (hwfIn : TF.PLoop.Tbl.WF PackedState
          { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap })
        (hwfOut : TF.PLoop.Tbl.WF PackedState tableOut),
        @TF.PLoopProof.MergeOK _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0)
          ⟨{ data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }, hwfIn⟩
          (bufSlice nBytes 0 nLen.toNat) (bufSlice bBytes m.toNat bLen.toNat)
          ⟨tableOut, hwfOut⟩ (bufSlice nextOut.bytes 0 nextOut.len.toNat) := by
  letI : VSet {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF PackedState t} PackedState :=
    TF.PLoop.tblVSet PackedState cap0 hcap0
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
    intro m tData tMask tCount tHasSent htSz htCap nBytes nCap nLen hnSz hnCap hnLen
      tableOut nextOut hrem hwfIn hi
    let tableIn : TF.PLoop.Tbl :=
      { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }
    rw [insertBatch] at hi
    split at hi
    · rename_i hm
      have hmlt : m.toNat < bLen.toNat := USize.lt_iff_toNat_lt.mp hm
      have hm1 : (m + 1).toNat = m.toNat + 1 := usize_add_one_toNat hm
      let t : PackedState := ⟨bBytes.ugetUInt64LE (m <<< 3) (bufOff hbSz hbCap hm)⟩
      have htEq : t = bufElem bBytes m.toNat := bufElem_ugetUInt64LE hbSz hbCap hm
      have hslice : bufSlice bBytes m.toNat bLen.toNat = t :: bufSlice bBytes (m + 1).toNat bLen.toNat := by
        rw [htEq, hm1]
        exact bufSlice_cons bBytes m.toNat bLen.toNat hmlt
      dsimp only at hi
      cases hins : tableIn.insert t with
      | none => rw [hins] at hi; cases hi
      | some p =>
        obtain ⟨⟨d', m', c', hs', hsz', hcap'⟩, isNew⟩ := p
        rw [hins] at hi
        obtain ⟨hwf1, hmem1, hnew1⟩ :=
          TF.PLoop.insert_spec tableIn hwfIn t
            { data := d', mask := m', count := c', hasSent := hs', hsz := hsz', hcap := hcap' }
            isNew hins
        cases isNew with
        | false =>
          obtain ⟨_, hwfOut, ha, hb, hc, hd⟩ :=
            ih (bLen.toNat - (m + 1).toNat) (by omega) (m + 1)
              d' m' c' hs' hsz' hcap' nBytes nCap nLen hnSz hnCap hnLen
              tableOut nextOut rfl hwf1 hi
          refine ⟨hwfIn, hwfOut, ?_, ?_, ?_, ?_⟩
          · intro j
            change TF.PLoop.Tbl.Mem PackedState tableOut j ↔
              TF.PLoop.Tbl.Mem PackedState tableIn j ∨ j ∈ bufSlice bBytes m.toNat bLen.toNat
            have haj := ha j
            change TF.PLoop.Tbl.Mem PackedState tableOut j ↔
              TF.PLoop.Tbl.Mem PackedState { data := d', mask := m', count := c', hasSent := hs', hsz := hsz', hcap := hcap' } j ∨
              j ∈ bufSlice bBytes (m + 1).toNat bLen.toNat at haj
            rw [haj, hmem1 j, hslice, List.mem_cons]
            exact or_assoc
          · intro j hj
            rw [hslice]
            rcases hb j hj with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem _ h1)
          · exact hc
          · intro j hj hnm
            change ¬ TF.PLoop.Tbl.Mem PackedState tableIn j at hnm
            rw [hslice, List.mem_cons] at hj
            rcases hj with rfl | hj'
            · cases hnew1 hnm
            · by_cases hjt : j = t
              · subst hjt; cases hnew1 hnm
              · refine hd j hj' (fun hM => ?_)
                change TF.PLoop.Tbl.Mem PackedState
                  { data := d', mask := m', count := c', hasSent := hs', hsz := hsz', hcap := hcap' } j at hM
                rcases (hmem1 j).mp hM with h1 | h1
                · exact hnm h1
                · exact hjt h1
        | true =>
          have hstepBuf : ∀ (nBytes1 : ByteArray) (nCap1 nLen1 : USize)
              (hnSz1 : nCap1.toNat * 8 ≤ nBytes1.size) (hnCap1 : nCap1.toNat * 8 ≤ 2 ^ 32)
              (hnLen1 : nLen1 ≤ nCap1),
              bufSlice nBytes1 0 nLen1.toNat = bufSlice nBytes 0 nLen.toNat ++ [t] →
              insertBatch bBytes bLen hbSz hbCap (m + 1) d' m' c' hs' hsz' hcap'
                nBytes1 nCap1 nLen1 hnSz1 hnCap1 hnLen1 = .ok tableOut nextOut →
              ∃ (hwfIn : TF.PLoop.Tbl.WF PackedState tableIn) (hwfOut : TF.PLoop.Tbl.WF PackedState tableOut),
                @MergeOK _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0)
                  ⟨tableIn, hwfIn⟩ (bufSlice nBytes 0 nLen.toNat) (bufSlice bBytes m.toNat bLen.toNat)
                  ⟨tableOut, hwfOut⟩ (bufSlice nextOut.bytes 0 nextOut.len.toNat) := by
            intro nBytes1 nCap1 nLen1 hnSz1 hnCap1 hnLen1 hbuf1 hi1
            obtain ⟨_, hwfOut, ha, hb, hc, hd⟩ :=
              ih (bLen.toNat - (m + 1).toNat) (by omega) (m + 1)
                d' m' c' hs' hsz' hcap' nBytes1 nCap1 nLen1 hnSz1 hnCap1 hnLen1
                tableOut nextOut rfl hwf1 hi1
            refine ⟨hwfIn, hwfOut, ?_, ?_, ?_, ?_⟩
            · intro j
              change TF.PLoop.Tbl.Mem PackedState tableOut j ↔
                TF.PLoop.Tbl.Mem PackedState tableIn j ∨ j ∈ bufSlice bBytes m.toNat bLen.toNat
              have haj := ha j
              change TF.PLoop.Tbl.Mem PackedState tableOut j ↔
                TF.PLoop.Tbl.Mem PackedState { data := d', mask := m', count := c', hasSent := hs', hsz := hsz', hcap := hcap' } j ∨
                j ∈ bufSlice bBytes (m + 1).toNat bLen.toNat at haj
              rw [haj, hmem1 j, hslice, List.mem_cons]
              exact or_assoc
            · intro j hj
              rw [hslice]
              rcases hb j hj with h1 | h1
              · rw [hbuf1, List.mem_append, List.mem_singleton] at h1
                rcases h1 with h1 | rfl
                · exact Or.inl h1
                · exact Or.inr List.mem_cons_self
              · exact Or.inr (List.mem_cons_of_mem _ h1)
            · intro j hj
              exact hc j (by rw [hbuf1, List.mem_append]; exact Or.inl hj)
            · intro j hj hnm
              change ¬ TF.PLoop.Tbl.Mem PackedState tableIn j at hnm
              rw [hslice, List.mem_cons] at hj
              rcases hj with rfl | hj'
              · exact hc t (by rw [hbuf1]; simp)
              · by_cases hjt : j = t
                · subst hjt; exact hc t (by rw [hbuf1]; simp)
                · refine hd j hj' (fun hM => ?_)
                  change TF.PLoop.Tbl.Mem PackedState
                    { data := d', mask := m', count := c', hasSent := hs', hsz := hsz', hcap := hcap' } j at hM
                  rcases (hmem1 j).mp hM with h1 | h1
                  · exact hnm h1
                  · exact hjt h1
          dsimp only at hi
          split at hi
          · rename_i hn
            exact hstepBuf _ _ _ _ _ _ (bufSlice_usetUInt64LE_push hnSz hnCap hn t) hi
          · cases hg : growAndPush nBytes nCap nLen t with
            | none => rw [hg] at hi; cases hi
            | some g =>
              rw [hg] at hi
              exact hstepBuf g.bytes g.cap g.len g.hsz g.hcap g.hlen
                (growAndPush_spec hnSz hnLen hg) hi
    · rename_i hnm
      cases hi
      have hge : bLen.toNat ≤ m.toNat := by
        have h1 : ¬ (m.toNat < bLen.toNat) := fun h => hnm (USize.lt_iff_toNat_lt.mpr h)
        omega
      rw [bufSlice_empty bBytes m.toNat bLen.toNat hge]
      refine ⟨hwfIn, hwfIn, fun j => by simp [VSet.Mem], fun j hj => Or.inl hj,
        fun j hj => hj, fun j hj => by simp at hj⟩

/-! ## 5. Ghost invariant across `levelBatched` and `bfs` -/

structure PlainInv {σ : Type}
    {sys : Sys σ} {step : PackedState → List PackedState}
    {chk : PackedState → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (cap0 : Nat) (hcap0 : 0 < cap0)
    (t : TF.PLoop.Tbl) (pending : List PackedState) (viol : UInt64) : Prop where
  wf : TF.PLoop.Tbl.WF PackedState t
  inv_zero : viol = 0 →
    @Inv _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0) σ sys step chk I.R ⟨t, wf⟩ pending
  viol_pos : viol > 0 → ∃ s k, Reach sys s ∧ I.R s k ∧ chk k = false

private theorem uint64_zero_or_pos (v : UInt64) : v = 0 ∨ v > 0 := by
  by_cases h : v = 0
  · exact Or.inl h
  · right
    change (0 : UInt64) < v
    rw [UInt64.lt_iff_toNat_lt]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hne : v.toNat ≠ 0 := fun hz => h (UInt64.toNat_inj.mp hz)
    omega

theorem levelBatched_spec {σ : Type} {sys : Sys σ} {good : σ → Prop}
    (n pcMask : UInt64)
    (I : Impl sys (plainSuccs n) (plainChk n) good)
    (cap0 : Nat) (hcap0 : 0 < cap0)
    (fBytes : ByteArray) (fLen : USize)
    (hfSz : fLen.toNat * 8 ≤ fBytes.size) (hfCap : fLen.toNat * 8 ≤ 2 ^ 32)
    (bLimit : USize) :
    ∀ (rem : Nat) (j : USize)
      (table : TF.PLoop.Tbl) (next batch : U64Buf) (transitions viol acc : UInt64)
      (table' : TF.PLoop.Tbl) (next' batch' : U64Buf) (transitions' viol' acc' : UInt64),
      fLen.toNat - j.toNat = rem →
      PlainInv I cap0 hcap0 table (bufSlice fBytes j.toNat fLen.toNat ++ bufSlice next.bytes 0 next.len.toNat) viol →
      levelBatched n pcMask fBytes fLen hfSz hfCap j bLimit table next batch transitions viol acc
        = .ok table' next' batch' transitions' viol' acc' →
      PlainInv I cap0 hcap0 table' (bufSlice next'.bytes 0 next'.len.toNat) viol' := by
  letI : VSet {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF PackedState t} PackedState :=
    TF.PLoop.tblVSet PackedState cap0 hcap0
  intro rem
  induction rem using Nat.strongRecOn with
  | _ rem ih =>
    intro j table next batch transitions viol acc table' next' batch' transitions' viol' acc' hrem hInv hl
    rw [levelBatched] at hl
    split at hl
    · rename_i hj
      have hjlt : j.toNat < fLen.toNat := USize.lt_iff_toNat_lt.mp hj
      let s0 : PackedState := ⟨fBytes.ugetUInt64LE (j <<< 3) (bufOff hfSz hfCap hj)⟩
      let viol0 : UInt64 := if critCountP n s0 0 0 > 1 then incViol viol else viol
      rcases batch with ⟨bBytes, bCap, bLen0, hbSz, hbCap, hbLen0⟩
      dsimp only at hl
      cases heo : _root_.expandBatch n pcMask fBytes fLen hfSz hfCap j hj s0 0 bBytes bCap bLimit 0 hbSz hbCap USize.zero_le viol0 with
      | overflow => rw [heo] at hl; cases hl
      | ok j1 batch1 viol1 =>
        rw [heo] at hl
        dsimp only at hl
        obtain ⟨hj1gt, hj1le, hbatchBuf, hv1Zero, hv1Pos⟩ :=
          expandBatch_spec n pcMask fBytes fLen hfSz hfCap bCap bLimit hbCap
            _ j hj s0 0 bBytes 0 hbSz USize.zero_le viol0 j1 batch1 viol1 rfl heo
        have hs0 : s0 = bufElem fBytes j.toNat := bufElem_ugetUInt64LE hfSz hfCap hj
        have hCcons : bufSlice fBytes j.toNat j1.toNat = s0 :: bufSlice fBytes (j.toNat + 1) j1.toNat := by
          rw [hs0]; exact bufSlice_cons fBytes j.toNat j1.toNat hj1gt
        have hbatchEq : bufSlice batch1.bytes 0 batch1.len.toNat =
            (bufSlice fBytes j.toNat j1.toNat).flatMap (plainSuccs n) := by
          rw [hbatchBuf, show (0 : USize).toNat = 0 from rfl,
              bufSlice_empty bBytes 0 0 (Nat.le_refl _), List.nil_append,
              hCcons, List.flatMap_cons]
          rfl
        have hsplit : bufSlice fBytes j.toNat fLen.toNat =
            bufSlice fBytes j.toNat j1.toNat ++ bufSlice fBytes j1.toNat fLen.toNat :=
          bufSlice_append fBytes j.toNat j1.toNat fLen.toNat (by omega) hj1le
        rcases next with ⟨nBytes, nCap, nLen, hnSz, hnCap, hnLen⟩
        rcases table with ⟨tData, tMask, tCount, tHasSent, htSz, htCap⟩
        dsimp only at hl
        cases hins : insertBatch batch1.bytes batch1.len _ _ 0 tData tMask tCount tHasSent htSz htCap
            nBytes nCap nLen hnSz hnCap hnLen with
        | full => rw [hins] at hl; cases hl
        | ok table1 next1 =>
          rw [hins] at hl
          obtain ⟨hwf0, hwf1, hmerge⟩ :=
            insertBatch_spec cap0 hcap0 batch1.bytes batch1.len _ _ _ 0
              tData tMask tCount tHasSent htSz htCap nBytes nCap nLen hnSz hnCap hnLen
              table1 next1 rfl hInv.wf hins
          have hmergeC : @MergeOK _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0)
              ⟨{ data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }, hwf0⟩
              (bufSlice nBytes 0 nLen.toNat)
              ((bufSlice fBytes j.toNat j1.toNat).flatMap (plainSuccs n))
              ⟨table1, hwf1⟩ (bufSlice next1.bytes 0 next1.len.toNat) := by
            simpa [hbatchEq] using hmerge
          have hInv1 : PlainInv I cap0 hcap0 table1
              (bufSlice fBytes j1.toNat fLen.toNat ++ bufSlice next1.bytes 0 next1.len.toNat) viol1 := by
            refine ⟨hwf1, ?_, ?_⟩
            · intro hv1
              obtain ⟨hv0Eq, hallTail⟩ := hv1Zero hv1
              have hcrit0 : ¬ (critCountP n s0 0 0 > 1) ∧ viol = 0 := by
                dsimp only [viol0] at hv0Eq
                split at hv0Eq
                · exact absurd hv0Eq (incViol_ne_zero viol)
                · rename_i hng; exact ⟨hng, hv0Eq⟩
              have hallC : ∀ x ∈ bufSlice fBytes j.toNat j1.toNat, plainChk n x = true := by
                intro x hx
                rw [hCcons, List.mem_cons] at hx
                rcases hx with rfl | hx
                · exact (plainChk_eq_true_iff_not_gt n s0).mpr hcrit0.1
                · exact hallTail x hx
              have hI0 := hInv.inv_zero hcrit0.2
              have hI0' : @Inv _ PackedState (TF.PLoop.tblVSet PackedState cap0 hcap0) σ sys (plainSuccs n) (plainChk n) I.R
                  ⟨{ data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap }, hwf0⟩
                  (bufSlice fBytes j.toNat j1.toNat ++ bufSlice fBytes j1.toNat fLen.toNat ++ bufSlice nBytes 0 nLen.toNat) := by
                simpa [hsplit, List.append_assoc] using hI0
              exact batch_inv I hI0' hallC hmergeC
            · intro hv1
              rcases uint64_zero_or_pos viol with hv0 | hvPos
              · have hbad : ∃ x ∈ bufSlice fBytes j.toNat j1.toNat, plainChk n x = false := by
                  rcases hv1Pos hv1 with hv0Pos | ⟨x, hx, hcf⟩
                  · dsimp only [viol0] at hv0Pos
                    split at hv0Pos
                    · rename_i hgt
                      exact ⟨s0, by rw [hCcons]; simp, (plainChk_eq_false_iff_gt n s0).mpr hgt⟩
                    · rw [hv0] at hv0Pos; cases hv0Pos
                  · exact ⟨x, by rw [hCcons]; exact List.mem_cons_of_mem _ hx, hcf⟩
                obtain ⟨x, hxC, hcf⟩ := hbad
                have hI0 := hInv.inv_zero hv0
                have hxMem : TF.PLoop.Tbl.Mem PackedState
                    { data := tData, mask := tMask, count := tCount, hasSent := tHasSent, hsz := htSz, hcap := htCap } x :=
                  hI0.i3 x (by rw [hsplit]; simp [hxC])
                obtain ⟨σ0, hreach, hR⟩ := hI0.i1 x hxMem
                exact ⟨σ0, x, hreach, hR, hcf⟩
              · exact hInv.viol_pos hvPos
          exact ih (fLen.toNat - j1.toNat) (by omega) j1
            table1 next1 batch1 _ viol1 _ table' next' batch' transitions' viol' acc' rfl hInv1 hl
    · rename_i hnj
      cases hl
      have hge : fLen.toNat ≤ j.toNat := by
        have h1 : ¬ (j.toNat < fLen.toNat) := fun h => hnj (USize.lt_iff_toNat_lt.mpr h)
        omega
      rw [bufSlice_empty fBytes j.toNat fLen.toNat hge, List.nil_append] at hInv
      exact hInv

theorem bfs_spec {σ : Type} {sys : Sys σ} {good : σ → Prop}
    (n pcMask : UInt64) (bLimit : USize)
    (I : Impl sys (plainSuccs n) (plainChk n) good)
    (cap0 : Nat) (hcap0 : 0 < cap0) :
    ∀ (fuel : Nat) (front next batch : U64Buf)
      (table : TF.PLoop.Tbl) (count transitions viol acc : UInt64) (res : PlainResult),
      PlainInv I cap0 hcap0 table (bufSlice front.bytes 0 front.len.toNat) viol →
      _root_.bfs n pcMask bLimit fuel front next batch table count transitions viol acc = some res →
      PlainInv I cap0 hcap0 res.table [] res.violations := by
  intro fuel
  induction fuel with
  | zero =>
    intro front next batch table count transitions viol acc res hInv hb
    simp only [_root_.bfs] at hb
    split at hb
    · cases hb
    · rename_i hnl
      cases hb
      have h0 : front.len.toNat = 0 := by
        have h1 : ¬ ((0 : USize).toNat < front.len.toNat) := fun h => hnl (USize.lt_iff_toNat_lt.mpr h)
        have hz : (0 : USize).toNat = 0 := rfl
        omega
      rw [h0, bufSlice_empty front.bytes 0 0 (Nat.le_refl _)] at hInv
      exact hInv
  | succ fuel ih =>
    intro front next batch table count transitions viol acc res hInv hb
    simp only [_root_.bfs] at hb
    split at hb
    · have hInv0 : PlainInv I cap0 hcap0 table
          (bufSlice front.bytes (0 : USize).toNat front.len.toNat ++
            bufSlice next.bytes 0 (0 : USize).toNat) viol := by
        have hz : (0 : USize).toNat = 0 := rfl
        rw [hz, bufSlice_empty next.bytes 0 0 (Nat.le_refl _), List.append_nil]
        exact hInv
      cases hl : levelBatched n pcMask front.bytes front.len _ _ 0 bLimit
          table { next with len := 0, hlen := USize.zero_le } batch transitions viol acc with
      | err => rw [hl] at hb; cases hb
      | ok table1 next1 batch1 transitions1 viol1 acc1 =>
        rw [hl] at hb
        have hInv1 :=
          levelBatched_spec n pcMask I cap0 hcap0 front.bytes front.len _ _ bLimit
            _ 0 table { next with len := 0, hlen := USize.zero_le } batch transitions viol acc
            table1 next1 batch1 transitions1 viol1 acc1 rfl hInv0 hl
        exact ih next1 { front with len := 0, hlen := USize.zero_le } batch1 table1 _ transitions1 viol1 acc1 res hInv1 hb
    · rename_i hnl
      cases hb
      have h0 : front.len.toNat = 0 := by
        have h1 : ¬ ((0 : USize).toNat < front.len.toNat) := fun h => hnl (USize.lt_iff_toNat_lt.mpr h)
        have hz : (0 : USize).toNat = 0 := rfl
        omega
      rw [h0, bufSlice_empty front.bytes 0 0 (Nat.le_refl _)] at hInv
      exact hInv

end PackedPlainSound

/-! ## 6. Headline soundness theorem: `packedplain_sound` -/

/-- **End-to-end soundness of `PackedPlain`**: for any `N` supported by the packed layout
(`N ≠ 1 ∧ N ≤ 8`, i.e., `N ∈ {0, 2, 3, 4, 5, 6, 7, 8}`), if `runPackedPlain N capBits fuel`
(the exact batched BFS function executed by `PackedPlain.main`) terminates with `some res`:
- if `res.violations = 0`, then every reachable state of the plain Peterson filter lock model
  `petersonSys N` satisfies `mutex`, and `res.table` contains packed encodings of exactly the
  reachable states;
- if `res.violations > 0`, then some reachable state of `petersonSys N` violates `mutex`. -/
theorem packedplain_sound (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (capBits fuel : Nat) (res : PlainResult)
    (hr : runPackedPlain N capBits fuel = some res) :
    (res.violations = 0 →
      (∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s) ∧
      (∀ s, TF.PLoopProof.Reach (petersonSys N) s →
        ∃ k, TF.PLoop.Tbl.Mem PackedState res.table k ∧ PetersonR N s k.bits) ∧
      (∀ k, TF.PLoop.Tbl.Mem PackedState res.table k →
        ∃ s, TF.PLoopProof.Reach (petersonSys N) s ∧ PetersonR N s k.bits)) ∧
    (res.violations > 0 →
      ∃ s, TF.PLoopProof.Reach (petersonSys N) s ∧ ¬ mutex s) := by
  let I : TF.PLoopProof.Impl (petersonSys N)
      (PackedPlainSound.plainSuccs N.toUInt64)
      (PackedPlainSound.plainChk N.toUInt64) mutex :=
    (petersonImplP N hN).of_equiv
      (PackedPlainSound.plainSuccs_mem_iff N hN)
      (PackedPlainSound.plainChk_eq N hN)
  have hcap : 0 < 1 <<< capBits := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.two_pow_pos capBits
  letI : TF.PLoopProof.VSet {t : TF.PLoop.Tbl // TF.PLoop.Tbl.WF PackedState t} PackedState :=
    TF.PLoop.tblVSet PackedState (1 <<< capBits) hcap
  unfold runPackedPlain at hr
  dsimp only at hr
  cases hins : (TF.PLoop.Tbl.empty 8 (1 <<< capBits)).insert (⟨0⟩ : PackedState) with
  | none => rw [hins] at hr; cases hr
  | some p =>
    obtain ⟨table0, isNew0⟩ := p
    rw [hins] at hr
    dsimp only at hr
    split at hr
    · rename_i hf0
      have hwfE : TF.PLoop.Tbl.WF PackedState (TF.PLoop.Tbl.empty 8 (1 <<< capBits)) := by
        simpa [TF.PLoop.PRec.nw] using TF.PLoop.empty_wf (K := PackedState) (1 <<< capBits) hcap
      have hnotE : ∀ x : PackedState, ¬ TF.PLoop.Tbl.Mem PackedState (TF.PLoop.Tbl.empty 8 (1 <<< capBits)) x := by
        intro x
        simpa [TF.PLoop.PRec.nw] using TF.PLoop.not_mem_empty (K := PackedState) (1 <<< capBits) x
      obtain ⟨hwf0, hmem0, _⟩ :=
        TF.PLoop.insert_spec (K := PackedState) (TF.PLoop.Tbl.empty 8 (1 <<< capBits)) hwfE ⟨0⟩ table0 isNew0 hins
      have hmem0' : ∀ x : PackedState, TF.PLoop.Tbl.Mem PackedState table0 x ↔ x = ⟨0⟩ := by
        intro x
        rw [hmem0 x]
        exact ⟨fun h => h.elim (fun h1 => absurd h1 (hnotE x)) id, Or.inr⟩
      let f0 := mkBuf 8192
      let f1 : U64Buf :=
        { f0 with
          bytes := f0.bytes.usetUInt64LE ((0 : USize) <<< 3) (⟨0⟩ : PackedState).bits (bufOff f0.hsz f0.hcap hf0),
          len := 1,
          hsz := by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact f0.hsz,
          hlen := by simpa using usize_add_one_le hf0 }
      have hf1Slice : PackedPlainSound.bufSlice f1.bytes 0 f1.len.toNat = [⟨0⟩] := by
        have h1 : (1 : USize).toNat = ((0 : USize) + 1).toNat := by simp
        change PackedPlainSound.bufSlice
          (f0.bytes.usetUInt64LE ((0 : USize) <<< 3) (⟨0⟩ : PackedState).bits (bufOff f0.hsz f0.hcap hf0))
          0 (1 : USize).toNat = [⟨0⟩]
        rw [h1, PackedPlainSound.bufSlice_usetUInt64LE_push f0.hsz f0.hcap hf0 ⟨0⟩]
        rw [show (0 : USize).toNat = 0 from rfl,
            PackedPlainSound.bufSlice_empty f0.bytes 0 0 (Nat.le_refl _), List.nil_append]
      have hInv0 : PackedPlainSound.PlainInv I (1 <<< capBits) hcap table0
          (PackedPlainSound.bufSlice f1.bytes 0 f1.len.toNat) 0 := by
        refine ⟨hwf0, fun _ => ?_, fun h => by cases h⟩
        rw [hf1Slice]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro k hk
          have hk0 : k = ⟨0⟩ := (hmem0' k).mp hk
          subst hk0
          exact ⟨plainInit N, TF.PLoopProof.Reach.init _ (by simp [petersonSys]), petersonR_init N⟩
        · intro k hk hnot
          have hk0 : k = ⟨0⟩ := (hmem0' k).mp hk
          subst hk0
          simp at hnot
        · intro k hk
          simp at hk; subst hk
          exact (hmem0' ⟨0⟩).mpr rfl
        · intro s hs
          simp [petersonSys] at hs; subst hs
          exact ⟨⟨0⟩, (hmem0' ⟨0⟩).mpr rfl, petersonR_init N⟩
      have hInvF :=
        PackedPlainSound.bfs_spec N.toUInt64 (mkPcMask N) _ I (1 <<< capBits) hcap
          fuel f1 (mkBuf 8192) (mkBuf (max 256 (N * 4 + 16))) table0 1 0 0 0 res hInv0 hr
      constructor
      · intro hv0
        obtain ⟨hreach_to, hmem_to, hmutex⟩ :=
          @TF.PLoopProof.sound_of_inv _ PackedState (TF.PLoop.tblVSet PackedState (1 <<< capBits) hcap)
            (PlainState N) (petersonSys N)
            (PackedPlainSound.plainSuccs N.toUInt64) (PackedPlainSound.plainChk N.toUInt64) mutex
            I ⟨res.table, hInvF.wf⟩ (hInvF.inv_zero hv0)
        exact ⟨hmutex, hreach_to, hmem_to⟩
      · intro hvpos
        obtain ⟨s, k, hreach, hRk, hchkf⟩ := hInvF.viol_pos hvpos
        refine ⟨s, hreach, ?_⟩
        intro hmut
        have hchkT : chkW N k.bits = true := (chkW_eq_true_iff_mutex hN.2 hRk).mpr hmut
        have hpeq : PackedPlainSound.plainChk N.toUInt64 k = chkW N k.bits :=
          PackedPlainSound.plainChk_eq N hN k
        rw [hpeq, hchkT] at hchkf
        cases hchkf
    · cases hr
