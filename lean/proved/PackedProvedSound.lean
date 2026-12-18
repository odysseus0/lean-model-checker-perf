import PackedProved
import PackedDriverProof
import PetersonRefine

/-! # End-to-end soundness of `PackedProved`

Connects the exact executable call in `PackedProved.main`
(`TF.PLoop.runDriver (fun s a f => expandFold n s 0 a f) (petersonChk n) capBits fuel #[⟨0⟩]`)
to the plain Peterson filter lock model (`petersonSys N`, `mutex`) from `PetersonRefine.lean`,
via `TF.PLoopProof.Impl.of_equiv` and `driver_sound`. -/

namespace PackedProvedSound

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

private theorem conflict_eq_conflictWLoop (N : Nat) (hN : N < 2 ^ 64)
    (s : PackedState) (i l : UInt64) :
    ∀ (k : Nat), k ≤ N →
      conflict N.toUInt64 s i l k.toUInt64 = conflictWLoop N s.bits i l k := by
  intro k
  induction hrem : N - k generalizing k with
  | zero =>
    intro hk
    have hge : ¬ (k < N) := by omega
    have hgeU : ¬ (k.toUInt64 < N.toUInt64) := by
      rw [toUInt64_lt_iff (by omega) hN]; exact hge
    rw [conflict, conflictWLoop]
    simp [hge, hgeU]
  | succ rem ih =>
    intro hk
    have hlt : k < N := by omega
    have hltU : k.toUInt64 < N.toUInt64 := (toUInt64_lt_iff (by omega) hN).mpr hlt
    rw [conflict, conflictWLoop]
    simp only [hlt, hltU, dite_true]
    have hrec : conflict N.toUInt64 s i l (k.toUInt64 + 1) = conflictWLoop N s.bits i l (k + 1) := by
      rw [toUInt64_add_one (by omega)]
      exact ih (k + 1) (by omega) (by omega)
    dsimp only [PackedState.level, levelW]
    by_cases hc : (k.toUInt64 != i && decide (s.bits >>> (5 * k.toUInt64 + 2) &&& 7 ≥ l)) = true
    · simp [hc]
    · simp [hc, hrec]

private theorem critCount_eq_critCountWLoop (N : Nat) (hN : N < 2 ^ 64)
    (s : PackedState) :
    ∀ (i : Nat) (acc : UInt64), i ≤ N →
      critCount N.toUInt64 s i.toUInt64 acc = critCountWLoop N s.bits i acc := by
  intro i
  induction hrem : N - i generalizing i with
  | zero =>
    intro acc hi
    have hge : ¬ (i < N) := by omega
    have hgeU : ¬ (i.toUInt64 < N.toUInt64) := by
      rw [toUInt64_lt_iff (by omega) hN]; exact hge
    rw [critCount, critCountWLoop]
    simp [hge, hgeU]
  | succ rem ih =>
    intro acc hi
    have hlt : i < N := by omega
    have hltU : i.toUInt64 < N.toUInt64 := (toUInt64_lt_iff (by omega) hN).mpr hlt
    rw [critCount, critCountWLoop]
    simp only [hlt, hltU, dite_true]
    rw [toUInt64_add_one (by omega)]
    exact ih (i + 1) (by omega) _ (by omega)

private theorem petersonSuccsGo_eq_map_succsWLoop (N : Nat) (hN : N < 2 ^ 64)
    (s : PackedState) :
    ∀ (i : Nat), i ≤ N →
      petersonSuccsGo N.toUInt64 s i.toUInt64 =
        (succsWLoop N s.bits i).map PackedState.mk := by
  intro i
  induction hrem : N - i generalizing i with
  | zero =>
    intro hi
    have hge : ¬ (i < N) := by omega
    have hgeU : ¬ (i.toUInt64 < N.toUInt64) := by
      rw [toUInt64_lt_iff (by omega) hN]; exact hge
    rw [petersonSuccsGo, succsWLoop]
    simp [hge, hgeU]
  | succ rem ih =>
    intro hi
    have hlt : i < N := by omega
    have hltU : i.toUInt64 < N.toUInt64 := (toUInt64_lt_iff (by omega) hN).mpr hlt
    have hrec : petersonSuccsGo N.toUInt64 s (i.toUInt64 + 1) =
        (succsWLoop N s.bits (i + 1)).map PackedState.mk := by
      rw [toUInt64_add_one (by omega)]
      exact ih (i + 1) (by omega) (by omega)
    rw [petersonSuccsGo, succsWLoop]
    simp only [hlt, hltU, dite_true, hrec]
    unfold stepProcW
    have hconf : ∀ l, conflict N.toUInt64 s i.toUInt64 l 0 = conflictW N s.bits i.toUInt64 l := by
      intro l
      exact conflict_eq_conflictWLoop N hN s i.toUInt64 l 0 (Nat.zero_le N)
    dsimp only [PackedState.pc, PackedState.level, PackedState.victim,
      PackedState.setPc, PackedState.setLevel, PackedState.setVictim,
      pcW, levelW, victimW, setPcW, setLevelW, setVictimW]
    by_cases h0 : (s.bits >>> (5 * i.toUInt64) &&& 3 == 0) = true
    · simp [h0]
    · simp only [h0]
      by_cases h1 : (s.bits >>> (5 * i.toUInt64) &&& 3 == 1) = true
      · simp [h1]
      · simp only [h1]
        by_cases h2 : (s.bits >>> (5 * i.toUInt64) &&& 3 == 2) = true
        · simp only [h2, ite_true, hconf]
          by_cases hc : (conflictW N s.bits i.toUInt64 (s.bits >>> (5 * i.toUInt64 + 2) &&& 7) &&
              s.bits >>> (5 * N.toUInt64 + 3 * ((s.bits >>> (5 * i.toUInt64 + 2) &&& 7) - 1)) &&& 7 == i.toUInt64) = true
          · simp [hc]
          · simp only [hc]
            by_cases hl : (s.bits >>> (5 * i.toUInt64 + 2) &&& 7 == N.toUInt64 - 1) = true <;>
              simp [hl]
        · simp [h2]

/-- Decode a packed state word back into a `PlainState N`. -/
def decodePlain (N : Nat) (p : PackedState) : PlainState N where
  pc i := (pcW p.bits i.val.toUInt64).toNat
  level i := (levelW p.bits i.val.toUInt64).toNat
  victim l := (victimW N.toUInt64 p.bits (l.val + 1).toUInt64).toNat

theorem decodePlain_of_petersonR {N : Nat} {s : PlainState N} {p : PackedState}
    (hR : PetersonR N s p.bits) : decodePlain N p = s := by
  apply PlainState.ext
  · intro i; exact hR.enc_pc i
  · intro i; exact hR.enc_level i
  · intro l; exact hR.enc_victim l

private theorem nodup_map_on {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2 (fun x hx y hy =>
      hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b, hb, hfb⟩
    have hba : b = a := hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb
    subst hba
    exact hnd.1 hb

end PackedProvedSound

/-- Exact list equality between `petersonSuccs` (`UInt64`-indexed) and `succsP` (`Nat`-indexed). -/
theorem petersonSuccs_eq (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) (s : PackedState) :
    petersonSuccs N.toUInt64 s = succsP N s :=
  PackedProvedSound.petersonSuccsGo_eq_map_succsWLoop N (by omega) s 0 (Nat.zero_le N)

/-- Membership equivalence between `petersonSuccs` and `succsP`. -/
theorem petersonSuccs_mem_iff (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) (s k' : PackedState) :
    k' ∈ petersonSuccs N.toUInt64 s ↔ k' ∈ succsP N s := by
  rw [petersonSuccs_eq N hN s]

/-- Equivalence between the executable check `petersonChk` and the specification check `chkP`. -/
theorem petersonChk_eq (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8) (s : PackedState) :
    petersonChk N.toUInt64 s = chkP N s := by
  unfold petersonChk chkP chkW critCountW
  have hcc : critCount N.toUInt64 s 0 0 = critCountWLoop N s.bits 0 0 :=
    PackedProvedSound.critCount_eq_critCountWLoop N (by omega) s 0 0 (Nat.zero_le N)
  rw [hcc]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    gt_iff_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  omega

/-- **End-to-end soundness of `PackedProved`**: for any `N` supported by the packed layout
(`N ≠ 1 ∧ N ≤ 8`), if the exact `runDriver` call executed by `PackedProved.main` terminates
with `some res`:
- if `res.violations = 0`, every reachable state of `petersonSys N` satisfies `mutex`, and
  `res.count` is the exact number of reachable plain states (via a duplicate-free list `S`);
- if `res.violations > 0`, some reachable plain state of `petersonSys N` violates `mutex`. -/
theorem packedproved_sound (N : Nat) (hN : N ≠ 1 ∧ N ≤ 8)
    (capBits fuel : Nat) (res : TF.PLoop.DriverResult)
    (hr : TF.PLoop.runDriver (fun s a f => expandFold N.toUInt64 s 0 a f)
            (petersonChk N.toUInt64) capBits fuel #[⟨0⟩] = some res) :
    (res.violations = 0 →
      (∀ s, TF.PLoopProof.Reach (petersonSys N) s → mutex s) ∧
      (∃ S : List (PlainState N), S.Nodup ∧
        (∀ s, s ∈ S ↔ TF.PLoopProof.Reach (petersonSys N) s) ∧
        res.count = S.length)) ∧
    (res.violations > 0 →
      ∃ s, TF.PLoopProof.Reach (petersonSys N) s ∧ ¬ mutex s) := by
  let I : TF.PLoopProof.Impl (petersonSys N) (petersonSuccs N.toUInt64) (petersonChk N.toUInt64) mutex :=
    (petersonImplP N hN).of_equiv (petersonSuccs_mem_iff N hN) (petersonChk_eq N hN)
  obtain ⟨_, ⟨L, hLnd, hLmem, hLcnt, _, _⟩, hzero, hpos⟩ :=
    driver_sound I
      (fun s a f => expandFold N.toUInt64 s 0 a f)
      (fun s a => petersonFold_eq_foldl N.toUInt64 s a TF.PLoop.visit)
      #[⟨0⟩]
      (by intro k hk; simp at hk; subst hk; exact ⟨plainInit N, by simp [petersonSys], petersonR_init N⟩)
      (by intro s hs; simp [petersonSys] at hs; subst hs; exact ⟨⟨0⟩, by simp, petersonR_init N⟩)
      capBits fuel res hr
  constructor
  · intro hv0
    obtain ⟨hreach_to, hmem_to, hmutex⟩ := hzero hv0
    refine ⟨hmutex, L.map (PackedProvedSound.decodePlain N), ?_, ?_, ?_⟩
    · refine PackedProvedSound.nodup_map_on hLnd (fun a ha b hb hab => ?_)
      obtain ⟨sa, _, hRa⟩ := hmem_to a ((hLmem a).mp ha)
      obtain ⟨sb, _, hRb⟩ := hmem_to b ((hLmem b).mp hb)
      have hda : PackedProvedSound.decodePlain N a = sa :=
        PackedProvedSound.decodePlain_of_petersonR hRa
      have hdb : PackedProvedSound.decodePlain N b = sb :=
        PackedProvedSound.decodePlain_of_petersonR hRb
      have hsab : sa = sb := by rw [← hda, ← hdb, hab]
      subst hsab
      have hbits : a.bits = b.bits := PetersonR.unique_word hN.2 hRa hRb
      cases a; cases b; congr
    · intro s
      constructor
      · intro hs
        obtain ⟨k, hkL, rfl⟩ := List.mem_map.mp hs
        obtain ⟨s', hs', hRk⟩ := hmem_to k ((hLmem k).mp hkL)
        rw [PackedProvedSound.decodePlain_of_petersonR hRk]
        exact hs'
      · intro hs
        obtain ⟨k, hkMem, hRk⟩ := hreach_to s hs
        exact List.mem_map.mpr ⟨k, (hLmem k).mpr hkMem,
          PackedProvedSound.decodePlain_of_petersonR hRk⟩
    · simp [hLcnt]
  · intro hvpos
    obtain ⟨s, k, hreach, hRk, hchkf⟩ := hpos hvpos
    refine ⟨s, hreach, ?_⟩
    intro hmut
    have hchkT : chkW N k.bits = true := (chkW_eq_true_iff_mutex hN.2 hRk).mpr hmut
    have hpeq : petersonChk N.toUInt64 k = chkW N k.bits := petersonChk_eq N hN k
    rw [hpeq, hchkT] at hchkf
    cases hchkf
