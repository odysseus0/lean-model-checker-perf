import PackedDriver
import PackedLoopTable

/-! # Soundness and `runW` refinement of the array-based BFS driver

Proves:
1. Probe-chain completeness and duplicate-freedom (`Tbl.Good`, `insert_good`) for `TF.PLoop.Tbl`
   whenever the initial capacity is a power of 2 (`1 <<< capBits`).
2. `driver_sound`: generic soundness of `TF.PLoop.runDriver` (the exact function called by
   `PackedProved.main`) for any `TF.PLoopProof.Impl sys step chk good`, covering:
   - table well-formedness (`Tbl.WF`),
   - exact visited count (`res.count`), transition count (`res.transitions`), and violation count
     (`res.violations`) via a duplicate-free enumeration `L` of the visited keys,
   - when `res.violations = 0`: exact reachability correspondence and `∀ s, Reach sys s → good s`
     (matching `runW_sound`),
   - when `res.violations > 0`: existence of a reachable violating state.
3. `driver_refines_runW`: when `runDriver` finishes with `violations = 0`, `TF.PLoopProof.runW`
   (for any batch size `B > 0`) also finishes with `.done W` over the exact same visited key set. -/

namespace TF.PLoop

open TF.PLoopProof

/-! ## Section 1: Power-of-2 probe-chain completeness and duplicate-freedom for `Tbl` -/

theorem pow2_pos (b : Nat) : 0 < 1 <<< b := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.two_pow_pos b

theorem one_shiftLeft_eq_pow2 (b : Nat) : 1 <<< b = 2 ^ b := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

theorem pow2_dvd_usize {b : Nat} (hb : 2 ^ b ≤ 2 ^ 32) : 2 ^ b ∣ USize.size := by
  have hb32 : b ≤ 32 := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hb
  have hnb : 32 ≤ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> omega
  have hsz : USize.size = 2 ^ System.Platform.numBits := rfl
  rw [hsz]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem and_mask_eq_mod {m : USize} {b : Nat} (hm : m.toNat + 1 = 2 ^ b) (x : USize) :
    (x &&& m).toNat = x.toNat % 2 ^ b := by
  rw [USize.toNat_and, show m.toNat = 2 ^ b - 1 by omega, Nat.and_two_pow_sub_one_eq_mod]

theorem add_one_mod_pow2 {b : Nat} (hb : 2 ^ b ≤ 2 ^ 32) (i : USize) (d : Nat) :
    ((i + 1).toNat + d) % 2 ^ b = (i.toNat + (d + 1)) % 2 ^ b := by
  have hdvd : 2 ^ b ∣ USize.size := pow2_dvd_usize hb
  have h1 : (i + 1).toNat % 2 ^ b = (i.toNat + 1) % 2 ^ b := by
    rw [USize.toNat_add, USize.toNat_one]
    exact Nat.mod_mod_of_dvd (i.toNat + 1) hdvd
  rw [Nat.add_mod, h1, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]

/-- Probe-chain invariant: every occupied slot `j` is reachable from its key's hash through
only occupied slots strictly before it. -/
def ProbeChain (K : Type) [PRec K] (cap : Nat) (d u : ByteArray) : Prop :=
  ∀ j, j < cap → u.get! j ≠ 0 →
    let k := PRec.readAt (K := K) d (j * (8 * PRec.nw K))
    let h := (PRec.hash k).toUSize.toNat
    ∃ dist, dist < cap ∧
      (h + dist) % cap = j ∧
      ∀ d', d' < dist → u.get! ((h + d') % cap) ≠ 0

/-- No two distinct occupied slots hold the same key. -/
def NoDupSlots (K : Type) [PRec K] (cap : Nat) (d u : ByteArray) : Prop :=
  ∀ i j, i < cap → j < cap → u.get! i ≠ 0 → u.get! j ≠ 0 →
    PRec.readAt (K := K) d (i * (8 * PRec.nw K)) =
    PRec.readAt (K := K) d (j * (8 * PRec.nw K)) → i = j

/-- Full table invariant for power-of-2 tables: well-formed, power-of-2 capacity,
valid probe chains, and no duplicate keys. -/
def Tbl.Good (K : Type) [PRec K] (t : Tbl) : Prop :=
  Tbl.WF K t ∧
  (∃ b, t.mask.toNat + 1 = 2 ^ b) ∧
  ProbeChain K (t.mask.toNat + 1) t.data t.used ∧
  NoDupSlots K (t.mask.toNat + 1) t.data t.used

section goodTable
variable {K : Type} [PRec K] [PRecLaws K]

theorem place_preserves_chain_nodup {cap : Nat} {d u : ByteArray}
    (hd : d.size = cap * (8 * PRec.nw K)) (hu : u.size = cap)
    (hchain : ProbeChain K cap d u) (hnodup : NoDupSlots K cap d u)
    {j : Nat} (hj : j < cap) (hfree : u.get! j = 0)
    (k : K) (hnew : ¬ AMem K cap d u k)
    (hdist : ∃ dist, dist < cap ∧
      ((PRec.hash k).toUSize.toNat + dist) % cap = j ∧
      ∀ d', d' < dist → u.get! (((PRec.hash k).toUSize.toNat + d') % cap) ≠ 0) :
    ProbeChain K cap (PRec.writeAt k d (j * (8 * PRec.nw K))) (u.set! j 1) ∧
    NoDupSlots K cap (PRec.writeAt k d (j * (8 * PRec.nw K))) (u.set! j 1) := by
  have hR := PRecLaws.nw_pos (K := K)
  have hjd : j * (8 * PRec.nw K) + 8 * PRec.nw K ≤ d.size := by
    have := Nat.mul_le_mul_right (8 * PRec.nw K) (show j + 1 ≤ cap by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have frame : ∀ m, m ≠ j →
      PRec.readAt (K := K) (PRec.writeAt k d (j * (8 * PRec.nw K))) (m * (8 * PRec.nw K)) =
      PRec.readAt (K := K) d (m * (8 * PRec.nw K)) := by
    intro m hmj
    have hd2 := slot_disj (8 * PRec.nw K) m j hmj
    exact PRecLaws.readAt_congr _ _ _ (fun j' h1 h2 => PRecLaws.frame_write k d _ j' hjd (by omega))
  have hmono : ∀ s, u.get! s ≠ 0 → (u.set! j 1).get! s ≠ 0 := by
    intro s hs
    rw [set1_get u j s (by omega)]
    split
    · decide
    · exact hs
  constructor
  · intro m hm hum
    by_cases hmj : m = j
    · subst hmj
      have hr : PRec.readAt (K := K) (PRec.writeAt k d (m * (8 * PRec.nw K))) (m * (8 * PRec.nw K)) = k :=
        PRecLaws.readAt_write k d _ hjd
      dsimp only
      rw [hr]
      obtain ⟨dist, hdl, hde, hdu⟩ := hdist
      exact ⟨dist, hdl, hde, fun d' hd' => hmono _ (hdu d' hd')⟩
    · have hum0 : u.get! m ≠ 0 := by
        rw [set1_get u j m (by omega), ite_eq_right (fun h => absurd h.symm hmj)] at hum
        exact hum
      dsimp only
      rw [frame m hmj]
      obtain ⟨dist, hdl, hde, hdu⟩ := hchain m hm hum0
      exact ⟨dist, hdl, hde, fun d' hd' => hmono _ (hdu d' hd')⟩
  · intro i1 i2 hi1 hi2 hu1 hu2 heq
    by_cases h1 : i1 = j
    · subst h1
      by_cases h2 : i2 = i1
      · exact h2.symm
      · exfalso
        have hu2' : u.get! i2 ≠ 0 := by
          rw [set1_get u i1 i2 (by omega), ite_eq_right (fun h => absurd h.symm h2)] at hu2
          exact hu2
        rw [PRecLaws.readAt_write k d _ hjd, frame i2 h2] at heq
        exact hnew ⟨i2, hi2, hu2', heq.symm⟩
    · by_cases h2 : i2 = j
      · subst h2
        exfalso
        have hu1' : u.get! i1 ≠ 0 := by
          rw [set1_get u i2 i1 (by omega), ite_eq_right (fun h => absurd h.symm h1)] at hu1
          exact hu1
        rw [frame i1 h1, PRecLaws.readAt_write k d _ hjd] at heq
        exact hnew ⟨i1, hi1, hu1', heq⟩
      · have hu1' : u.get! i1 ≠ 0 := by
          rw [set1_get u j i1 (by omega), ite_eq_right (fun h => absurd h.symm h1)] at hu1; exact hu1
        have hu2' : u.get! i2 ≠ 0 := by
          rw [set1_get u j i2 (by omega), ite_eq_right (fun h => absurd h.symm h2)] at hu2; exact hu2
        rw [frame i1 h1, frame i2 h2] at heq
        exact hnodup i1 i2 hi1 hi2 hu1' hu2' heq

theorem freeSlotU_chain (used : ByteArray) (mask : USize) (husz : mask.toNat + 1 ≤ used.size)
    {b : Nat} (hm : mask.toNat + 1 = 2 ^ b) (hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32) :
    ∀ n (fuel i : USize), fuel.toNat = n →
      freeSlotU used mask husz fuel i ≤ mask →
      ∃ dist, dist < fuel.toNat ∧
        (i.toNat + dist) % 2 ^ b = (freeSlotU used mask husz fuel i).toNat ∧
        ∀ d', d' < dist → used.get! ((i.toNat + d') % 2 ^ b) ≠ 0 := by
  have hb32 : 2 ^ b ≤ 2 ^ 32 := by omega
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel i hfn
    rw [freeSlotU]
    dsimp only
    split
    · intro hle
      have h1 := USize.le_iff_toNat_le.mp hle
      rw [mask_add1_toNat hcap] at h1
      omega
    · rename_i h0
      have hpos : 0 < fuel.toNat := by
        have hne : fuel ≠ 0 := by intro heq; subst heq; simp at h0
        exact Nat.pos_of_ne_zero (fun hz => hne (USize.toNat_inj.mp hz))
      split
      · intro _
        refine ⟨0, hpos, ?_, fun d' hd' => by omega⟩
        simpa using (and_mask_eq_mod hm i).symm
      · rename_i hnz
        intro hle
        have hlt : (fuel - 1).toNat < n := by
          rw [← hfn]; exact usize_sub_one_toNat_lt (by simpa using h0)
        obtain ⟨dist, hdl, hde, hdu⟩ := ih (fuel - 1).toNat hlt (fuel - 1) (i + 1) rfl hle
        have hf1 : (fuel - 1).toNat = fuel.toNat - 1 := by
          have h1 : (1 : USize) ≤ fuel := USize.le_iff_toNat_le.mpr (by simp; omega)
          rw [USize.toNat_sub_of_le fuel 1 h1]; simp
        refine ⟨dist + 1, by omega, ?_, fun d' hd' => ?_⟩
        · rw [← add_one_mod_pow2 hb32 i dist]; exact hde
        · cases d' with
          | zero =>
            rw [Nat.add_zero, ← and_mask_eq_mod hm i, ← ba_uget_eq used (i &&& mask) (offUsed husz i)]
            simpa using hnz
          | succ d'' =>
            rw [← add_one_mod_pow2 hb32 i d'']
            exact hdu d'' (by omega)

theorem probeU_chain (k : K) (data used : ByteArray) (mask : USize)
    (hsz : (mask.toNat + 1) * (8 * PRec.nw K) ≤ data.size)
    (husz : mask.toNat + 1 ≤ used.size)
    (hcap : (mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    {b : Nat} (hm : mask.toNat + 1 = 2 ^ b) :
    ∀ n (fuel i : USize), fuel.toNat = n →
      probeU k data used mask hsz husz hcap hnw fuel i ≤ mask →
      ∃ dist, dist < fuel.toNat ∧
        (i.toNat + dist) % 2 ^ b = (probeU k data used mask hsz husz hcap hnw fuel i).toNat ∧
        used.get! (probeU k data used mask hsz husz hcap hnw fuel i).toNat = 0 ∧
        ∀ d', d' < dist →
          used.get! ((i.toNat + d') % 2 ^ b) ≠ 0 ∧
          PRec.readAt (K := K) data (((i.toNat + d') % 2 ^ b) * (8 * PRec.nw K)) ≠ k := by
  have hcap8 : (mask.toNat + 1) * 8 ≤ 2 ^ 32 := by
    have : (mask.toNat + 1) * 8 ≤ (mask.toNat + 1) * (8 * PRec.nw K) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hb32 : 2 ^ b ≤ 2 ^ 32 := by omega
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro fuel i hfn
    rw [probeU]
    dsimp only
    split
    · intro hle
      have h1 := USize.le_iff_toNat_le.mp hle
      rw [mask_add2_toNat hcap8] at h1
      omega
    · rename_i h0
      have hpos : 0 < fuel.toNat := by
        have hne : fuel ≠ 0 := by intro heq; subst heq; simp at h0
        exact Nat.pos_of_ne_zero (fun hz => hne (USize.toNat_inj.mp hz))
      split
      · rename_i hz
        intro _
        refine ⟨0, hpos, by simpa using (and_mask_eq_mod hm i).symm, ?_, fun d' hd' => by omega⟩
        rw [← ba_uget_eq used (i &&& mask) (offUsed husz i)]
        simpa using hz
      · rename_i hnz
        split
        · intro hle
          have h1 := USize.le_iff_toNat_le.mp hle
          rw [mask_add1_toNat hcap8] at h1
          omega
        · rename_i hneq
          intro hle
          have hlt : (fuel - 1).toNat < n := by
            rw [← hfn]; exact usize_sub_one_toNat_lt (by simpa using h0)
          obtain ⟨dist, hdl, hde, hfree, hdu⟩ := ih (fuel - 1).toNat hlt (fuel - 1) (i + 1) rfl hle
          have hf1 : (fuel - 1).toNat = fuel.toNat - 1 := by
            have h1 : (1 : USize) ≤ fuel := USize.le_iff_toNat_le.mpr (by simp; omega)
            rw [USize.toNat_sub_of_le fuel 1 h1]; simp
          refine ⟨dist + 1, by omega, ?_, hfree, fun d' hd' => ?_⟩
          · rw [← add_one_mod_pow2 hb32 i dist]; exact hde
          · cases d' with
            | zero =>
              rw [Nat.add_zero, ← and_mask_eq_mod hm i]
              refine ⟨?_, ?_⟩
              · rw [← ba_uget_eq used (i &&& mask) (offUsed husz i)]
                simpa using hnz
              · intro heq
                have hj : (i &&& mask).toNat ≤ mask.toNat := and_le i mask
                have htrue : PRec.eqAtU k data (slotOff (PRec.nw K) (i &&& mask))
                    (offSlot hsz hcap hnw hj) = true := by
                  rw [PRecLaws.eqAtU_eq, slotOff_toNat hj hcap hnw, PRecLaws.eqAt_iff]
                  exact heq
                exact hneq htrue
            | succ d'' =>
              rw [← add_one_mod_pow2 hb32 i d'']
              exact hdu d'' (by omega)

theorem growGo_good (old : Tbl) (hndOld : NoDupSlots K (old.mask.toNat + 1) old.data old.used)
    (hszO : (old.mask.toNat + 1) * (8 * PRec.nw K) ≤ old.data.size)
    (hcapO : (old.mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    (mask' : USize) {b' : Nat} (hm' : mask'.toNat + 1 = 2 ^ b')
    (hcap' : (mask'.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32) :
    ∀ n (hn : n ≤ old.mask.toNat + 1) d hsz' u husz' d' u',
      d.size = (mask'.toNat + 1) * (8 * PRec.nw K) →
      u.size = mask'.toNat + 1 →
      ProbeChain K (mask'.toNat + 1) d u →
      NoDupSlots K (mask'.toNat + 1) d u →
      (∀ i, i < n → old.used.get! i ≠ 0 →
        ¬ AMem K (mask'.toNat + 1) d u (PRec.readAt (K := K) old.data (i * (8 * PRec.nw K)))) →
      growGo K old hszO hcapO hnw mask' hcap' n hn d hsz' u husz' = some (d', u') →
      ProbeChain K (mask'.toNat + 1) d' u' ∧ NoDupSlots K (mask'.toNat + 1) d' u' := by
  have hcap'8 : (mask'.toNat + 1) * 8 ≤ 2 ^ 32 := by
    have : (mask'.toNat + 1) * 8 ≤ (mask'.toNat + 1) * (8 * PRec.nw K) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  intro n
  induction n with
  | zero =>
    intro hn d hsz' u husz' d' u' _ _ hch hnd _ h
    simp only [growGo, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hch, hnd⟩
  | succ n ih =>
    intro hn d hsz' u husz' d' u' hd hu hch hnd hdisj h
    simp only [growGo] at h
    have hltO : n < USize.size := by
      have hs := USize.le_size; have := old.hcap; omega
    have hnuEq : (USize.ofNat n).toNat = n := USize.toNat_ofNat_of_lt' hltO
    split at h
    · exact ih (by omega) d hsz' u husz' d' u' hd hu hch hnd
        (fun i hi => hdisj i (by omega)) h
    · rename_i h0
      have h0' : old.used.get! n ≠ 0 := by
        rw [ba_uget_eq, hnuEq] at h0; simpa using h0
      split at h
      · rename_i hle
        have hnu : (USize.ofNat n).toNat ≤ old.mask.toNat := by rw [hnuEq]; omega
        let k : K := PRec.readAtU old.data (slotOff (PRec.nw K) (USize.ofNat n)) (offSlot hszO hcapO hnw hnu)
        have hkEq : k = PRec.readAt (K := K) old.data (n * (8 * PRec.nw K)) := by
          dsimp [k]
          rw [PRecLaws.readAtU_eq, slotOff_toNat hnu hcapO hnw, hnuEq]
        let j : USize := freeSlotU u mask' husz' (mask' + 1) (PRec.hash k).toUSize
        obtain ⟨hjc, hjf⟩ := freeSlotU_spec u mask' husz' hcap'8 _ (mask' + 1) (PRec.hash k).toUSize rfl hle
        obtain ⟨dist, hdl, hde, hdu⟩ := freeSlotU_chain u mask' husz' hm' hcap'8 _ (mask' + 1) (PRec.hash k).toUSize rfl hle
        rw [mask_add1_toNat hcap'8] at hdl
        have hjd : (slotOff (PRec.nw K) j).toNat = j.toNat * (8 * PRec.nw K) :=
          slotOff_toNat (USize.le_iff_toNat_le.mp hle) hcap' hnw
        have hd1Eq : PRec.writeAtU k d (slotOff (PRec.nw K) j) (offSlot hsz' hcap' hnw (USize.le_iff_toNat_le.mp hle)) =
            PRec.writeAt k d (j.toNat * (8 * PRec.nw K)) := by
          rw [PRecLaws.writeAtU_eq, hjd]
        have hu1Eq : u.uset j 1 (offUsed_le husz' (USize.le_iff_toNat_le.mp hle)) = u.set! j.toNat 1 :=
          ba_uset_eq u j 1 _
        have hnew : ¬ AMem K (mask'.toNat + 1) d u k := by
          rw [hkEq]; exact hdisj n (by omega) h0'
        obtain ⟨hch1, hnd1⟩ := place_preserves_chain_nodup hd hu hch hnd hjc hjf k hnew
          ⟨dist, hdl, by rw [hm']; exact hde, fun d'' hd'' => by rw [hm']; exact hdu d'' hd''⟩
        have hdisj1 : ∀ i, i < n → old.used.get! i ≠ 0 →
            ¬ AMem K (mask'.toNat + 1) (PRec.writeAt k d (j.toNat * (8 * PRec.nw K))) (u.set! j.toNat 1)
              (PRec.readAt (K := K) old.data (i * (8 * PRec.nw K))) := by
          intro i hi hui hmem
          rcases (amem_place hd hu hjc hjf k _).mp hmem with h1 | h1
          · exact hdisj i (by omega) hui h1
          · rw [hkEq] at h1
            have := hndOld i n (by omega) (by omega) hui h0' h1
            omega
        exact ih (by omega) _ _ _ _ d' u'
          (by rw [PRec.size_writeAtU]; exact hd)
          (by rw [size_uset_ba]; exact hu)
          (by rw [hd1Eq, hu1Eq]; exact hch1)
          (by rw [hd1Eq, hu1Eq]; exact hnd1)
          (by rw [hd1Eq, hu1Eq]; exact hdisj1) h
      · cases h

theorem grow_good (t : Tbl) (hg : Tbl.Good K t) (t1 : Tbl) (h : Tbl.grow (K := K) t = some t1) :
    Tbl.Good K t1 ∧ ∀ x, Tbl.Mem K t1 x ↔ Tbl.Mem K t x := by
  obtain ⟨hw, ⟨b, hb⟩, hch, hnd⟩ := hg
  obtain ⟨hw1, hmem⟩ := grow_spec t hw t1 h
  refine ⟨⟨hw1, ?_⟩, hmem⟩
  unfold Tbl.grow at h
  dsimp only at h
  split at h
  · rename_i hcnd
    split at h
    · cases h
    · rename_i d u hgGo
      split at h
      · rename_i hsz'
        cases h
        have hlt' : (t.mask.toNat + 1) * 2 - 1 < USize.size := by
          have hs := USize.le_size
          have h1 : (t.mask.toNat + 1) * 2 * 8 ≤ (t.mask.toNat + 1) * 2 * (8 * PRec.nw K) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
        have hm' : (USize.ofNat ((t.mask.toNat + 1) * 2 - 1)).toNat + 1 = 2 ^ (b + 1) := by
          rw [USize.toNat_ofNat_of_lt' hlt', Nat.pow_succ]; omega
        have hm'2 : (USize.ofNat ((t.mask.toNat + 1) * 2 - 1)).toNat + 1 = (t.mask.toNat + 1) * 2 := by
          rw [USize.toNat_ofNat_of_lt' hlt']; omega
        have hch0 : ProbeChain K ((USize.ofNat ((t.mask.toNat + 1) * 2 - 1)).toNat + 1)
            (zeros ((t.mask.toNat + 1) * 2 * (8 * PRec.nw K))) (zeros ((t.mask.toNat + 1) * 2)) := by
          intro j _ huj; exact absurd ((zeros_spec _).2 j) huj
        have hnd0 : NoDupSlots K ((USize.ofNat ((t.mask.toNat + 1) * 2 - 1)).toNat + 1)
            (zeros ((t.mask.toNat + 1) * 2 * (8 * PRec.nw K))) (zeros ((t.mask.toNat + 1) * 2)) := by
          intro i _ _ _ hui; exact absurd ((zeros_spec _).2 i) hui
        have hdisj0 : ∀ i, i < t.mask.toNat + 1 → t.used.get! i ≠ 0 →
            ¬ AMem K ((USize.ofNat ((t.mask.toNat + 1) * 2 - 1)).toNat + 1)
              (zeros ((t.mask.toNat + 1) * 2 * (8 * PRec.nw K))) (zeros ((t.mask.toNat + 1) * 2))
              (PRec.readAt (K := K) t.data (i * (8 * PRec.nw K))) := by
          intro i _ _ ⟨j, _, huj, _⟩; exact huj ((zeros_spec _).2 j)
        obtain ⟨hch1, hnd1⟩ := growGo_good t hnd hcnd.1 _ hcnd.2.2
          (USize.ofNat ((t.mask.toNat + 1) * 2 - 1)) hm' _
          (t.mask.toNat + 1) (Nat.le_refl _)
          (zeros ((t.mask.toNat + 1) * 2 * (8 * PRec.nw K))) _
          (zeros ((t.mask.toNat + 1) * 2)) _ d u
          (by rw [(zeros_spec _).1, hm'2]) (by rw [(zeros_spec _).1, hm'2])
          hch0 hnd0 hdisj0 hgGo
        exact ⟨⟨b + 1, hm'⟩, hch1, hnd1⟩
      · cases h
  · cases h

theorem placeWith_good (t : Tbl) (hg : Tbl.Good K t) (k : K)
    (hsz : (t.mask.toNat + 1) * (8 * PRec.nw K) ≤ t.data.size)
    (hcap : (t.mask.toNat + 1) * (8 * PRec.nw K) ≤ 2 ^ 32)
    (hnw : 0 < PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32)
    (t' : Tbl) (b : Bool)
    (h : Tbl.placeWith t k hsz hcap hnw = some (t', b)) :
    Tbl.Good K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (b = true ↔ ¬ Tbl.Mem K t k) := by
  obtain ⟨hw, ⟨bits, hbits⟩, hch, hnd⟩ := hg
  obtain ⟨hw', hmem, hnew⟩ := placeWith_spec t hw k hsz hcap hnw t' b h
  obtain ⟨hd, hu, _⟩ := hw
  have hcap8 : (t.mask.toNat + 1) * 8 ≤ 2 ^ 32 := by
    have : (t.mask.toNat + 1) * 8 ≤ (t.mask.toNat + 1) * (8 * PRec.nw K) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  unfold Tbl.placeWith at h
  dsimp only at h
  let r := probeU k t.data t.used t.mask hsz t.husz hcap hnw (t.mask + 1) (PRec.hash k).toUSize
  change (if r == t.mask + 1 then some (t, false)
    else if hle : r ≤ t.mask then
      some ({ data := PRec.writeAtU k t.data (slotOff (PRec.nw K) r) (offSlot hsz hcap hnw (USize.le_iff_toNat_le.mp hle)),
              used := t.used.uset r 1 (offUsed_le t.husz (USize.le_iff_toNat_le.mp hle)),
              mask := t.mask, count := t.count + 1,
              hsz := by rw [PRec.size_writeAtU]; exact t.hsz,
              husz := by rw [size_uset_ba]; exact t.husz,
              hcap := t.hcap }, true)
    else none) = some (t', b) at h
  split at h
  · cases h
    refine ⟨⟨hw', ⟨bits, hbits⟩, hch, hnd⟩, hmem, ?_⟩
    exact ⟨fun hc => (by cases hc), fun hn => (by have := hnew hn; cases this)⟩
  · split at h
    · rename_i hle
      obtain ⟨dist, hdl, hde, hrf, hdu⟩ := probeU_chain k t.data t.used t.mask hsz t.husz hcap hnw hbits
        _ (t.mask + 1) (PRec.hash k).toUSize rfl hle
      rw [mask_add1_toNat hcap8] at hdl
      have hrc : r.toNat < t.mask.toNat + 1 := by
        have := USize.le_iff_toNat_le.mp hle; omega
      have hnotmem : ¬ Tbl.Mem K t k := by
        rintro ⟨j, hjc, huj, hrj⟩
        obtain ⟨dj, hdj_lt, hdj_eq, hdj_occ⟩ := hch j hjc huj
        rw [hrj] at hdj_eq hdj_occ
        rcases Nat.lt_trichotomy dist dj with hlt | heq | hgt
        · have := hdj_occ dist hlt
          rw [hbits] at this
          rw [hde] at this
          exact this hrf
        · subst heq
          rw [hbits] at hdj_eq
          rw [hde] at hdj_eq
          rw [hdj_eq] at hrf
          exact huj hrf
        · have := (hdu dj hgt).2
          rw [← hbits] at this
          rw [hdj_eq] at this
          exact this hrj
      cases h
      have hrd : (slotOff (PRec.nw K) r).toNat = r.toNat * (8 * PRec.nw K) :=
        slotOff_toNat (USize.le_iff_toNat_le.mp hle) hcap hnw
      have hdEq : PRec.writeAtU k t.data (slotOff (PRec.nw K) r) (offSlot hsz hcap hnw (USize.le_iff_toNat_le.mp hle)) =
          PRec.writeAt k t.data (r.toNat * (8 * PRec.nw K)) := by
        rw [PRecLaws.writeAtU_eq, hrd]
      have huEq : t.used.uset r 1 (offUsed_le t.husz (USize.le_iff_toNat_le.mp hle)) = t.used.set! r.toNat 1 :=
        ba_uset_eq t.used r 1 _
      obtain ⟨hch', hnd'⟩ := place_preserves_chain_nodup hd hu hch hnd hrc hrf k hnotmem
        ⟨dist, hdl, by rw [hbits]; exact hde, fun d' hd' => by rw [hbits]; exact (hdu d' hd').1⟩
      refine ⟨⟨hw', ⟨bits, hbits⟩, ?_, ?_⟩, hmem, ⟨fun _ => hnotmem, fun _ => rfl⟩⟩
      · simpa only [hdEq, huEq] using hch'
      · simpa only [hdEq, huEq] using hnd'
    · cases h

theorem place_good (t : Tbl) (hg : Tbl.Good K t) (k : K) (t' : Tbl) (b : Bool)
    (h : Tbl.place t k = some (t', b)) :
    Tbl.Good K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (b = true ↔ ¬ Tbl.Mem K t k) := by
  unfold Tbl.place at h
  split at h
  · exact placeWith_good t hg k _ _ _ t' b h
  · split at h
    · exact placeWith_good t hg k _ _ _ t' b h
    · cases h

theorem insert_good (t : Tbl) (hg : Tbl.Good K t) (k : K) (t' : Tbl) (b : Bool)
    (h : Tbl.insert t k = some (t', b)) :
    Tbl.Good K t' ∧ (∀ x, Tbl.Mem K t' x ↔ Tbl.Mem K t x ∨ x = k) ∧ (b = true ↔ ¬ Tbl.Mem K t k) := by
  unfold Tbl.insert at h
  split at h
  · rcases hg' : Tbl.grow (K := K) t with _ | t1
    · rw [hg'] at h; cases h
    · rw [hg'] at h
      obtain ⟨g1, m1⟩ := grow_good t hg t1 hg'
      obtain ⟨g2, m2, bn2⟩ := place_good t1 g1 k t' b h
      refine ⟨g2, fun x => (m2 x).trans (by rw [m1 x]), ?_⟩
      rw [bn2, m1 k]
  · exact place_good t hg k t' b h

theorem empty_good (capBits : Nat) :
    Tbl.Good K (Tbl.empty (8 * PRec.nw K) (1 <<< capBits)) := by
  have hpos := PRecLaws.nw_pos (K := K)
  have hbnd := PRecLaws.nw_bound (K := K)
  have hw := empty_wf (K := K) (1 <<< capBits) (pow2_pos capBits)
  refine ⟨hw, ?_, ?_, ?_⟩
  · unfold Tbl.empty
    dsimp only
    have hr : 8 ≤ 8 * PRec.nw K ∧ 8 * PRec.nw K < 2 ^ 32 := ⟨by omega, hbnd⟩
    simp only [hr, and_self, ite_true]
    split
    · rename_i hc
      have hlt : (1 <<< capBits) - 1 < USize.size := by
        have hs := USize.le_size
        have h1 : (1 <<< capBits) * 8 ≤ (1 <<< capBits) * (8 * PRec.nw K) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      refine ⟨capBits, ?_⟩
      rw [USize.toNat_ofNat_of_lt' hlt, one_shiftLeft_eq_pow2]
      have := Nat.two_pow_pos capBits
      omega
    · refine ⟨0, ?_⟩
      have hlt : 1 - 1 < USize.size := by have hs := USize.le_size; omega
      rw [USize.toNat_ofNat_of_lt' hlt]
  · intro j _ huj
    unfold Tbl.empty at huj
    dsimp only at huj
    exact absurd ((zeros_spec _).2 j) huj
  · intro i _ _ _ hui
    unfold Tbl.empty at hui
    dsimp only at hui
    exact absurd ((zeros_spec _).2 i) hui

end goodTable

/-! ## Section 2: Driver loop invariants and soundness -/

section driverProof

variable {K : Type} [PRec K] [PRecLaws K]

omit [PRecLaws K] in
private theorem foldl_visit_full (ks : List K) :
    ks.foldl (visit (K := K)) .full = .full := by
  induction ks with
  | nil => rfl
  | cons _ _ ih => simpa [visit] using ih

omit [PRecLaws K] in
private theorem foldl_visitInit_full (ks : List K) :
    ks.foldl (visitInit (K := K)) .full = .full := by
  induction ks with
  | nil => rfl
  | cons _ _ ih => simpa [visitInit] using ih

private theorem foldl_visitInit_spec (capBits : Nat) :
    ∀ (ks : List K) (t : Tbl) (next : Array K) (count transitions : Nat)
      (t' : Tbl) (next' : Array K) (count' transitions' : Nat),
      Tbl.Good K t →
      next.toList.Nodup →
      (∀ x, x ∈ next.toList ↔ Tbl.Mem K t x) →
      count = next.toList.length →
      ks.foldl visitInit (.ok t next count transitions) = .ok t' next' count' transitions' →
      ∃ (hg : Tbl.Good K t) (hg' : Tbl.Good K t'),
        @MergeOK {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
          ⟨t, hg.1⟩ next.toList ks ⟨t', hg'.1⟩ next'.toList ∧
        next'.toList.Nodup ∧
        (∀ x, x ∈ next'.toList ↔ Tbl.Mem K t' x) ∧
        count' = next'.toList.length ∧
        transitions' = transitions := by
  letI : VSet {t : Tbl // Tbl.WF K t} K := tblVSet K (1 <<< capBits) (pow2_pos capBits)
  intro ks
  induction ks with
  | nil =>
    intro t next count transitions t' next' count' transitions' hg hnd hmem hcnt h
    simp only [List.foldl_nil, Search.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨hg, hg, ⟨fun j => by simp [VSet.Mem], fun j hj => Or.inl hj,
      fun j hj => hj, fun j hj => by simp at hj⟩, hnd, hmem, hcnt, rfl⟩
  | cons k ks ih =>
    intro t next count transitions t' next' count' transitions' hg hnd hmem hcnt h
    simp only [List.foldl_cons, visitInit] at h
    cases hi : t.insert k with
    | none =>
      rw [hi] at h
      simp only at h
      rw [foldl_visitInit_full] at h
      cases h
    | some p =>
      obtain ⟨t1, isNew⟩ := p
      rw [hi] at h
      simp only at h
      obtain ⟨hg1, hm1, hnew⟩ := insert_good t hg k t1 isNew hi
      have hnd1 : (if isNew then next.push k else next).toList.Nodup := by
        cases isNew
        · exact hnd
        · simp only [ite_true, Array.toList_push]
          rw [List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          rintro rfl
          exact (hnew.mp rfl) ((hmem a).mp ha)
      have hmem1 : ∀ x, x ∈ (if isNew then next.push k else next).toList ↔ Tbl.Mem K t1 x := by
        intro x
        cases isNew
        · simp only [Bool.false_eq_true, ite_false]
          rw [hmem x, hm1 x]
          have htk : Tbl.Mem K t k := Classical.byContradiction (fun hn => by cases hnew.mpr hn)
          exact ⟨Or.inl, fun h1 => h1.elim id (fun e => e ▸ htk)⟩
        · simp only [ite_true, Array.toList_push, List.mem_append, List.mem_singleton]
          rw [hmem x, hm1 x]
      have hcnt1 : (if isNew then count + 1 else count) = (if isNew then next.push k else next).toList.length := by
        cases isNew
        · simpa using hcnt
        · simp [hcnt]
      obtain ⟨_, hg', ⟨ha, hb, hc, hd⟩, hnd', hmem', hcnt', htr'⟩ :=
        ih t1 _ _ transitions t' next' count' transitions' hg1 hnd1 hmem1 hcnt1 h
      have hFF : ∀ j, j ∈ next.toList → j ∈ (if isNew then next.push k else next).toList := by
        intro j hj; cases isNew <;> simp [hj]
      refine ⟨hg, hg', ⟨fun j => ?_, fun j hj => ?_, fun j hj => hc j (hFF j hj), fun j hj hnm => ?_⟩,
        hnd', hmem', hcnt', htr'⟩
      · change Tbl.Mem K t' j ↔ Tbl.Mem K t j ∨ j ∈ k :: ks
        have haj := ha j
        change Tbl.Mem K t' j ↔ Tbl.Mem K t1 j ∨ j ∈ ks at haj
        rw [haj, hm1 j]; simp only [List.mem_cons]; exact or_assoc
      · rcases hb j hj with h1 | h1
        · cases isNew
          · exact Or.inl (by simpa using h1)
          · simp only [ite_true, Array.toList_push, List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · change ¬ Tbl.Mem K t j at hnm
        rcases List.mem_cons.mp hj with rfl | hj'
        · have hbt : isNew = true := hnew.mpr hnm
          subst hbt
          exact hc j (by simp)
        · by_cases hjk : j = k
          · subst hjk
            have hbt : isNew = true := hnew.mpr hnm
            subst hbt
            exact hc j (by simp)
          · refine hd j hj' (fun hM => ?_)
            change Tbl.Mem K t1 j at hM
            rcases (hm1 j).mp hM with h1 | h1
            · exact hnm h1
            · exact hjk h1

private theorem foldl_visit_spec (capBits : Nat) (base : List K) :
    ∀ (ks : List K) (t : Tbl) (next : Array K) (count transitions : Nat)
      (t' : Tbl) (next' : Array K) (count' transitions' : Nat),
      Tbl.Good K t →
      (base ++ next.toList).Nodup →
      (∀ x, x ∈ base ++ next.toList ↔ Tbl.Mem K t x) →
      count = (base ++ next.toList).length →
      ks.foldl visit (.ok t next count transitions) = .ok t' next' count' transitions' →
      ∃ (hg : Tbl.Good K t) (hg' : Tbl.Good K t'),
        @MergeOK {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
          ⟨t, hg.1⟩ next.toList ks ⟨t', hg'.1⟩ next'.toList ∧
        (base ++ next'.toList).Nodup ∧
        (∀ x, x ∈ base ++ next'.toList ↔ Tbl.Mem K t' x) ∧
        count' = (base ++ next'.toList).length ∧
        transitions' = transitions + ks.length := by
  letI : VSet {t : Tbl // Tbl.WF K t} K := tblVSet K (1 <<< capBits) (pow2_pos capBits)
  intro ks
  induction ks with
  | nil =>
    intro t next count transitions t' next' count' transitions' hg hnd hmem hcnt h
    simp only [List.foldl_nil, Search.ok.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨hg, hg, ⟨fun j => by simp [VSet.Mem], fun j hj => Or.inl hj,
      fun j hj => hj, fun j hj => by simp at hj⟩, hnd, hmem, hcnt, by simp⟩
  | cons k ks ih =>
    intro t next count transitions t' next' count' transitions' hg hnd hmem hcnt h
    simp only [List.foldl_cons, visit] at h
    cases hi : t.insert k with
    | none =>
      rw [hi] at h
      simp only at h
      rw [foldl_visit_full] at h
      cases h
    | some p =>
      obtain ⟨t1, isNew⟩ := p
      rw [hi] at h
      simp only at h
      obtain ⟨hg1, hm1, hnew⟩ := insert_good t hg k t1 isNew hi
      have hnd1 : (base ++ (if isNew then next.push k else next).toList).Nodup := by
        cases isNew
        · exact hnd
        · simp only [ite_true, Array.toList_push, ← List.append_assoc]
          rw [List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          rintro rfl
          exact (hnew.mp rfl) ((hmem a).mp ha)
      have hmem1 : ∀ x, x ∈ base ++ (if isNew then next.push k else next).toList ↔ Tbl.Mem K t1 x := by
        intro x
        cases isNew
        · simp only [Bool.false_eq_true, ite_false]
          rw [hmem x, hm1 x]
          have htk : Tbl.Mem K t k := Classical.byContradiction (fun hn => by cases hnew.mpr hn)
          exact ⟨Or.inl, fun h1 => h1.elim id (fun e => e ▸ htk)⟩
        · simp only [ite_true, Array.toList_push, ← List.append_assoc, List.mem_append, List.mem_singleton]
          rw [← List.mem_append, hmem x, hm1 x]
      have hcnt1 : (if isNew then count + 1 else count) =
          (base ++ (if isNew then next.push k else next).toList).length := by
        cases isNew
        · simpa using hcnt
        · simp [hcnt, List.length_append, Nat.add_assoc]
      obtain ⟨_, hg', ⟨ha, hb, hc, hd⟩, hnd', hmem', hcnt', htr'⟩ :=
        ih t1 _ _ (transitions + 1) t' next' count' transitions' hg1 hnd1 hmem1 hcnt1 h
      have hFF : ∀ j, j ∈ next.toList → j ∈ (if isNew then next.push k else next).toList := by
        intro j hj; cases isNew <;> simp [hj]
      refine ⟨hg, hg', ⟨fun j => ?_, fun j hj => ?_, fun j hj => hc j (hFF j hj), fun j hj hnm => ?_⟩,
        hnd', hmem', hcnt', by simp only [List.length_cons]; omega⟩
      · change Tbl.Mem K t' j ↔ Tbl.Mem K t j ∨ j ∈ k :: ks
        have haj := ha j
        change Tbl.Mem K t' j ↔ Tbl.Mem K t1 j ∨ j ∈ ks at haj
        rw [haj, hm1 j]; simp only [List.mem_cons]; exact or_assoc
      · rcases hb j hj with h1 | h1
        · cases isNew
          · exact Or.inl (by simpa using h1)
          · simp only [ite_true, Array.toList_push, List.mem_append, List.mem_singleton] at h1
            rcases h1 with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · change ¬ Tbl.Mem K t j at hnm
        rcases List.mem_cons.mp hj with rfl | hj'
        · have hbt : isNew = true := hnew.mpr hnm
          subst hbt
          exact hc j (by simp)
        · by_cases hjk : j = k
          · subst hjk
            have hbt : isNew = true := hnew.mpr hnm
            subst hbt
            exact hc j (by simp)
          · refine hd j hj' (fun hM => ?_)
            change Tbl.Mem K t1 j at hM
            rcases (hm1 j).mp hM with h1 | h1
            · exact hnm h1
            · exact hjk h1

/-- Ghost loop invariant carried across `level` and `bfsLoop`. -/
structure StateInv {σ : Type}
    {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (capBits : Nat)
    (t : Tbl) (expanded pending : List K) (count transitions viol : Nat) : Prop where
  good : Tbl.Good K t
  nodup : (expanded ++ pending).Nodup
  mem_iff : ∀ k, k ∈ expanded ++ pending ↔ Tbl.Mem K t k
  count_eq : count = (expanded ++ pending).length
  trans_eq : transitions = (expanded.map (fun k => (step k).length)).sum
  viol_eq : viol = (expanded.filter (fun k => !chk k)).length
  inv_zero : viol = 0 →
    @Inv {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
      σ sys step chk I.R ⟨t, good.1⟩ pending
  viol_pos : viol > 0 → ∃ s k, Reach sys s ∧ I.R s k ∧ chk k = false

omit [PRecLaws K] in
private theorem level_full {foldSucc : K → Search K → (Search K → K → Search K) → Search K}
    {step : K → List K}
    (hfold : ∀ (s : K) (a : Search K), foldSucc s a visit = (step s).foldl visit a)
    (chk : K → Bool) (frontier : Array K) (j : Nat) (viol : Nat) :
    (level foldSucc chk frontier j .full viol).1 = .full := by
  suffices ∀ m j viol, frontier.size - j = m →
      (level foldSucc chk frontier j .full viol).1 = .full from this _ j viol rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro j viol hm
    rw [level]
    split
    · rename_i h
      dsimp only
      rw [hfold, foldl_visit_full]
      exact ih (frontier.size - (j + 1)) (by omega) (j + 1) _ rfl
    · rfl

private theorem level_spec {σ : Type}
    {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (capBits : Nat)
    (foldSucc : K → Search K → (Search K → K → Search K) → Search K)
    (hfold : ∀ (s : K) (a : Search K), foldSucc s a visit = (step s).foldl visit a)
    (frontier : Array K) :
    ∀ m j (_hj : j ≤ frontier.size) (t : Tbl) (next : Array K) (expanded : List K)
      (count transitions viol : Nat)
      (t' : Tbl) (next' : Array K) (count' transitions' viol' : Nat),
      frontier.size - j = m →
      StateInv I capBits t expanded (frontier.toList.drop j ++ next.toList) count transitions viol →
      level foldSucc chk frontier j (.ok t next count transitions) viol =
        (.ok t' next' count' transitions', viol') →
      ∃ expanded', StateInv I capBits t' expanded' next'.toList count' transitions' viol' := by
  letI : VSet {t : Tbl // Tbl.WF K t} K := tblVSet K (1 <<< capBits) (pow2_pos capBits)
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro j hj t next expanded count transitions viol t' next' count' transitions' viol' hm hS hl
    rw [level] at hl
    split at hl
    · rename_i hlt
      let s := frontier[j]
      let viol1 := if chk s then viol else viol + 1
      have hdrop : frontier.toList.drop j = s :: frontier.toList.drop (j + 1) := by
        have hltL : j < frontier.toList.length := by simpa using hlt
        rw [List.drop_eq_getElem_cons hltL]
        rfl
      have heqList : expanded ++ (frontier.toList.drop j ++ next.toList) =
          (expanded ++ [s] ++ frontier.toList.drop (j + 1)) ++ next.toList := by
        rw [hdrop]; simp [List.append_assoc]
      dsimp only at hl
      have hfoldS : foldSucc s (.ok t next count transitions) visit =
          (step s).foldl visit (.ok t next count transitions) := hfold s _
      change level foldSucc chk frontier (j + 1) (foldSucc s (.ok t next count transitions) visit) viol1 =
          (.ok t' next' count' transitions', viol') at hl
      rw [hfoldS] at hl
      cases hstep : (step s).foldl visit (.ok t next count transitions) with
      | full =>
        rw [hstep] at hl
        have := level_full hfold chk frontier (j + 1) viol1
        rw [hl] at this
        cases this
      | ok t1 next1 count1 transitions1 =>
        rw [hstep] at hl
        have hnd0 : (expanded ++ [s] ++ frontier.toList.drop (j + 1) ++ next.toList).Nodup := by
          rw [← heqList]; exact hS.nodup
        have hmem0 : ∀ x, x ∈ expanded ++ [s] ++ frontier.toList.drop (j + 1) ++ next.toList ↔ Tbl.Mem K t x := by
          intro x; rw [← heqList]; exact hS.mem_iff x
        have hcnt0 : count = (expanded ++ [s] ++ frontier.toList.drop (j + 1) ++ next.toList).length := by
          rw [← heqList]; exact hS.count_eq
        obtain ⟨hg0, hg1, hmerge, hnd1, hmem1, hcnt1, htr1⟩ :=
          foldl_visit_spec capBits (expanded ++ [s] ++ frontier.toList.drop (j + 1))
            (step s) t next count transitions t1 next1 count1 transitions1
            hS.good hnd0 hmem0 hcnt0 hstep
        have heqList1 : (expanded ++ [s]) ++ (frontier.toList.drop (j + 1) ++ next1.toList) =
            (expanded ++ [s] ++ frontier.toList.drop (j + 1)) ++ next1.toList := by
          simp [List.append_assoc]
        have hS1 : StateInv I capBits t1 (expanded ++ [s])
            (frontier.toList.drop (j + 1) ++ next1.toList) count1 transitions1 viol1 := by
          refine ⟨hg1, by rw [heqList1]; exact hnd1, fun x => by rw [heqList1]; exact hmem1 x,
            by rw [heqList1]; exact hcnt1, ?_, ?_, ?_, ?_⟩
          · rw [htr1, hS.trans_eq, List.map_append, List.sum_append]
            simp
          · dsimp only [viol1]
            rw [List.filter_append, List.length_append, ← hS.viol_eq]
            cases hc : chk s <;> simp [hc]
          · intro hv1
            have hboth : viol = 0 ∧ chk s = true := by
              dsimp only [viol1] at hv1
              cases hc : chk s
              · simp [hc] at hv1
              · simp [hc] at hv1; exact ⟨hv1, rfl⟩
            have hI0 := hS.inv_zero hboth.1
            have hI0' : @Inv {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
                σ sys step chk I.R ⟨t, hg0.1⟩ ([s] ++ frontier.toList.drop (j + 1) ++ next.toList) := by
              simpa [hdrop, List.append_assoc] using hI0
            have hmerge' : @MergeOK {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
                ⟨t, hg0.1⟩ next.toList ([s].flatMap step) ⟨t1, hg1.1⟩ next1.toList := by
              simpa using hmerge
            exact batch_inv I hI0' (fun k hk => by simp at hk; subst hk; exact hboth.2) hmerge'
          · intro hv1
            by_cases hv0 : viol > 0
            · exact hS.viol_pos hv0
            · have hvz : viol = 0 := by omega
              have hcf : chk s = false := by
                dsimp only [viol1] at hv1
                cases hc : chk s
                · rfl
                · simp [hc, hvz] at hv1
              have hI0 := hS.inv_zero hvz
              have hsMem : Tbl.Mem K t s := hI0.i3 s (by rw [hdrop]; simp)
              obtain ⟨σ0, hreach, hR⟩ := hI0.i1 s hsMem
              exact ⟨σ0, s, hreach, hR, hcf⟩
        exact ih (frontier.size - (j + 1)) (by omega) (j + 1) (by omega)
          t1 next1 (expanded ++ [s]) count1 transitions1 viol1 t' next' count' transitions' viol' rfl hS1 hl
    · rename_i hge
      simp only [Prod.mk.injEq, Search.ok.injEq] at hl
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := hl
      have hjEq : frontier.toList.drop j = [] := by
        apply List.drop_eq_nil_of_le
        have : frontier.toList.length = frontier.size := Array.length_toList
        omega
      rw [hjEq, List.nil_append] at hS
      exact ⟨expanded, hS⟩

private theorem bfsLoop_spec {σ : Type}
    {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (capBits : Nat)
    (foldSucc : K → Search K → (Search K → K → Search K) → Search K)
    (hfold : ∀ (s : K) (a : Search K), foldSucc s a visit = (step s).foldl visit a) :
    ∀ (fuel : Nat) (frontier : Array K) (t : Tbl) (next : Array K) (expanded : List K)
      (count transitions viol : Nat) (res : DriverResult),
      StateInv I capBits t expanded frontier.toList count transitions viol →
      bfsLoop foldSucc chk fuel frontier (.ok t next count transitions) viol = some res →
      ∃ L, StateInv I capBits res.table L [] res.count res.transitions res.violations := by
  intro fuel
  induction fuel with
  | zero =>
    intro frontier t next expanded count transitions viol res hS hb
    simp only [bfsLoop] at hb
    split at hb
    · rename_i he
      cases hb
      have hf : frontier.toList = [] := by
        rw [Array.isEmpty_iff_size_eq_zero] at he
        exact List.eq_nil_of_length_eq_zero (by simpa using he)
      rw [hf] at hS
      exact ⟨expanded, hS⟩
    · cases hb
  | succ fuel ih =>
    intro frontier t next expanded count transitions viol res hS hb
    simp only [bfsLoop] at hb
    split at hb
    · rename_i he
      cases hb
      have hf : frontier.toList = [] := by
        rw [Array.isEmpty_iff_size_eq_zero] at he
        exact List.eq_nil_of_length_eq_zero (by simpa using he)
      rw [hf] at hS
      exact ⟨expanded, hS⟩
    · cases hl : level foldSucc chk frontier 0 (.ok t #[] count transitions) viol with
      | mk a1 viol1 =>
        rw [hl] at hb
        cases a1 with
        | full => cases hb
        | ok t1 front1 count1 transitions1 =>
          have hS0 : StateInv I capBits t expanded (frontier.toList.drop 0 ++ (#[] : Array K).toList)
              count transitions viol := by
            simpa using hS
          obtain ⟨expanded1, hS1⟩ :=
            level_spec I capBits foldSucc hfold frontier frontier.size 0 (Nat.zero_le _)
              t #[] expanded count transitions viol t1 front1 count1 transitions1 viol1
              (by omega) hS0 hl
          exact ih front1 t1 #[] expanded1 count1 transitions1 viol1 res hS1 hb

end driverProof

end TF.PLoop

/-! ## Headline theorem: `driver_sound` -/

open TF.PLoop TF.PLoopProof

/-- Transport an `Impl` along extensionally equivalent `step'` and `chk'`.
Useful when a fast fold visits the same successors as `step` in a different order. -/
def TF.PLoopProof.Impl.of_equiv {σ K : Type} {sys : Sys σ}
    {step step' : K → List K} {chk chk' : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good)
    (hstep : ∀ k k', k' ∈ step' k ↔ k' ∈ step k)
    (hchk : ∀ k, chk' k = chk k) : Impl sys step' chk' good where
  R := I.R
  step_fwd s k hR hc k' hk' := I.step_fwd s k hR (by rw [← hchk k]; exact hc) k' ((hstep k k').mp hk')
  step_bwd s k hR hc t ht := by
    obtain ⟨k', hk', hRt⟩ := I.step_bwd s k hR (by rw [← hchk k]; exact hc) t ht
    exact ⟨k', (hstep k k').mpr hk', hRt⟩
  chk_spec s k hR hc := I.chk_spec s k hR (by rw [← hchk k]; exact hc)

/-- **Soundness of the executable BFS driver (`TF.PLoop.runDriver`)**, generic for any
`TF.PLoopProof.Impl`. Speaks directly about the exact function `PackedProved.main` calls. -/
theorem driver_sound {σ K : Type} [PRec K] [PRecLaws K]
    {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good)
    (foldSucc : K → Search K → (Search K → K → Search K) → Search K)
    (hfold : ∀ (s : K) (a : Search K), foldSucc s a visit = (step s).foldl visit a)
    (init : Array K)
    (h1 : ∀ k ∈ init.toList, ∃ s ∈ sys.init, I.R s k)
    (h0 : ∀ s ∈ sys.init, ∃ k ∈ init.toList, I.R s k)
    (capBits fuel : Nat) (res : DriverResult)
    (hr : runDriver foldSucc chk capBits fuel init = some res) :
    Tbl.WF K res.table ∧
    (∃ L : List K, L.Nodup ∧ (∀ k, k ∈ L ↔ Tbl.Mem K res.table k) ∧
      res.count = L.length ∧
      res.transitions = (L.map (fun k => (step k).length)).sum ∧
      res.violations = (L.filter (fun k => !chk k)).length) ∧
    (res.violations = 0 →
      (∀ s, Reach sys s → ∃ k, Tbl.Mem K res.table k ∧ I.R s k) ∧
      (∀ k, Tbl.Mem K res.table k → ∃ s, Reach sys s ∧ I.R s k) ∧
      (∀ s, Reach sys s → good s)) ∧
    (res.violations > 0 → ∃ s k, Reach sys s ∧ I.R s k ∧ chk k = false) := by
  letI : VSet {t : Tbl // Tbl.WF K t} K := tblVSet K (1 <<< capBits) (pow2_pos capBits)
  unfold runDriver at hr
  dsimp only at hr
  have hfoldInit : init.foldl visitInit
      (.ok (Tbl.empty (8 * PRec.nw K) (1 <<< capBits)) #[] 0 0) =
      init.toList.foldl visitInit
      (.ok (Tbl.empty (8 * PRec.nw K) (1 <<< capBits)) #[] 0 0) := by
    rw [← Array.foldl_toList]
  rw [hfoldInit] at hr
  cases ha0 : init.toList.foldl visitInit
      (.ok (Tbl.empty (8 * PRec.nw K) (1 <<< capBits)) #[] 0 0) with
  | full => rw [ha0] at hr; cases hr
  | ok t0 front0 count0 transitions0 =>
    rw [ha0] at hr
    obtain ⟨_, hg0, hmerge0, hnd0, hmem0, hcnt0, htr0⟩ :=
      TF.PLoop.foldl_visitInit_spec capBits init.toList
        (Tbl.empty (8 * PRec.nw K) (1 <<< capBits)) #[] 0 0 t0 front0 count0 transitions0
        (empty_good capBits) List.nodup_nil
        (fun x => by simp [not_mem_empty]) rfl ha0
    have hInv0 : @Inv {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
        σ sys step chk I.R ⟨t0, hg0.1⟩ front0.toList :=
      @start_inv {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
        σ sys step chk I.R init.toList h1 h0 ⟨t0, hg0.1⟩ front0.toList hmerge0
    have hS0 : StateInv I capBits t0 [] front0.toList count0 transitions0 0 :=
      ⟨hg0, by simpa using hnd0, fun x => by simpa using hmem0 x,
       by simpa using hcnt0, by simpa using htr0, rfl, fun _ => hInv0, fun h => by omega⟩
    obtain ⟨L, hSf⟩ := TF.PLoop.bfsLoop_spec I capBits foldSucc hfold fuel
      front0 t0 #[] [] count0 transitions0 0 res hS0 hr
    refine ⟨hSf.good.1, ⟨L, ?_, ?_, ?_, hSf.trans_eq, hSf.viol_eq⟩, ?_, hSf.viol_pos⟩
    · simpa using hSf.nodup
    · intro k; simpa using hSf.mem_iff k
    · simpa using hSf.count_eq
    · intro hv0
      exact @sound_of_inv {t : Tbl // Tbl.WF K t} K (tblVSet K (1 <<< capBits) (pow2_pos capBits))
        σ sys step chk good I ⟨res.table, hSf.good.1⟩ (hSf.inv_zero hv0)

/-! ## Section 3: Explicit refinement to `TF.PLoopProof.runW` -/

namespace TF.PLoopProof

private theorem list_filter_sub_step {K : Type} [DecidableEq K] (L V : List K) (k : K)
    (hkL : k ∈ L) (hL : L.Nodup) (hkV : k ∉ V) :
    (L.filter (fun x => decide (x ∉ k :: V))).length + 1 =
    (L.filter (fun x => decide (x ∉ V))).length := by
  induction L with
  | nil => simp at hkL
  | cons a as ih =>
    rw [List.nodup_cons] at hL
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hkL with rfl | hkas
    · have ha1 : decide (k ∉ k :: V) = false := by simp
      have ha2 : decide (k ∉ V) = true := by simp [hkV]
      rw [ha1, ha2]
      have hfilt : as.filter (fun x => decide (x ∉ k :: V)) = as.filter (fun x => decide (x ∉ V)) := by
        apply List.filter_congr
        intro x hx
        have hxa : x ≠ k := fun e => hL.1 (e ▸ hx)
        simp [hxa]
      rw [hfilt]; simp only [Bool.false_eq_true, ite_false, ite_true, List.length_cons]
    · have hka : a ≠ k := fun e => hL.1 (e ▸ hkas)
      have heq : decide (a ∉ k :: V) = decide (a ∉ V) := by simp [hka]
      rw [heq]
      have hrec := ih hkas hL.2
      cases decide (a ∉ V)
      · simp only [Bool.false_eq_true, ite_false]; exact hrec
      · simp only [ite_true, List.length_cons]; omega

private theorem list_filter_same {K : Type} [DecidableEq K] (L V : List K) (k : K) (hkV : k ∈ V) :
    L.filter (fun x => decide (x ∉ k :: V)) = L.filter (fun x => decide (x ∉ V)) := by
  apply List.filter_congr
  intro x _
  by_cases hxk : x = k
  · subst hxk; simp [hkV]
  · simp [hxk]

private theorem merge_listVSet_progress {K : Type} [DecidableEq K] (L : List K) (hL : L.Nodup) :
    ∀ (ks V F : List K),
      (∀ x ∈ ks, x ∈ L) →
      ∃ V' F',
        merge (S := List K) V F ks = some (V', F') ∧
        (∀ x, x ∈ V' ↔ x ∈ V ∨ x ∈ ks) ∧
        (∀ x ∈ F', x ∈ F ∨ x ∈ ks) ∧
        (L.filter (fun x => decide (x ∉ V'))).length + F'.length =
        (L.filter (fun x => decide (x ∉ V))).length + F.length := by
  intro ks
  induction ks with
  | nil =>
    intro V F _
    exact ⟨V, F, rfl, fun x => by simp, fun x hx => Or.inl hx, rfl⟩
  | cons k ks ih =>
    intro V F hks
    have hkL : k ∈ L := hks k List.mem_cons_self
    have hksL : ∀ x ∈ ks, x ∈ L := fun x hx => hks x (List.mem_cons_of_mem _ hx)
    simp only [merge]
    change ∃ V' F', merge (S := List K) (k :: V) (if decide (k ∉ V) then k :: F else F) ks = some (V', F') ∧ _
    obtain ⟨V', F', hm, hV', hF', hmeas⟩ := ih (k :: V) (if decide (k ∉ V) then k :: F else F) hksL
    refine ⟨V', F', hm, fun x => ?_, fun x hx => ?_, ?_⟩
    · rw [hV' x]; simp [or_assoc, or_comm, or_left_comm]
    · rcases hF' x hx with h1 | h1
      · by_cases hkV : k ∈ V
        · simp [hkV] at h1; exact Or.inl h1
        · simp [hkV] at h1
          rcases h1 with rfl | h1
          · exact Or.inr List.mem_cons_self
          · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem _ h1)
    · rw [hmeas]
      by_cases hkV : k ∈ V
      · rw [list_filter_same L V k hkV]
        have hf : decide (k ∉ V) = false := by simp [hkV]
        simp only [hf, Bool.false_eq_true, ite_false]
      · simp only [hkV, not_false_eq_true, decide_true, ite_true, List.length_cons]
        have hstep := list_filter_sub_step L V k hkL hL hkV
        omega

private theorem runW_listVSet_terminates {K : Type} [DecidableEq K]
    (step : K → List K) (chk : K → Bool) (B : Nat) (hB : 0 < B)
    (L : List K) (hL : L.Nodup)
    (hclosed : ∀ k ∈ L, chk k = true ∧ ∀ k' ∈ step k, k' ∈ L) :
    ∀ m (V rest next : List K),
      (∀ x ∈ V, x ∈ L) →
      (∀ x ∈ rest, x ∈ L) →
      (∀ x ∈ next, x ∈ L) →
      2 * (L.filter (fun x => decide (x ∉ V))).length + 2 * next.length + rest.length ≤ m →
      ∃ W, runW (S := List K) step chk B m V rest next = Result.done W ∧
        ∀ x ∈ W, x ∈ L := by
  intro m
  induction m with
  | zero =>
    intro V rest next hVL _ _ hle
    have hr0 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hn0 : next = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr0; subst hn0
    exact ⟨V, rfl, hVL⟩
  | succ m ih =>
    intro V rest next hVL hrL hnL hle
    simp only [runW]
    cases rest with
    | nil =>
      simp only [List.isEmpty_nil, ite_true]
      cases next with
      | nil => exact ⟨V, rfl, hVL⟩
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
        exact ih V (a :: as) [] hVL hnL (fun _ h => by simp at h) (by simp at hle ⊢; omega)
    | cons a as =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
      have hall : ((a :: as).take B).all chk = true := by
        rw [List.all_eq_true]
        intro k hk
        exact (hclosed k (hrL k (List.mem_of_mem_take hk))).1
      rw [hall]; simp only [ite_true]
      have hflatL : ∀ x ∈ ((a :: as).take B).flatMap step, x ∈ L := by
        intro x hx
        obtain ⟨k, hk, hxk⟩ := List.mem_flatMap.mp hx
        exact (hclosed k (hrL k (List.mem_of_mem_take hk))).2 x hxk
      obtain ⟨V', F', hm, hV', hF', hmeas⟩ := merge_listVSet_progress L hL _ V next hflatL
      rw [hm]
      have hV'L : ∀ x ∈ V', x ∈ L := fun x hx =>
        ((hV' x).mp hx).elim (hVL x) (hflatL x)
      have hdropL : ∀ x ∈ (a :: as).drop B, x ∈ L := fun x hx =>
        hrL x (List.mem_of_mem_drop hx)
      have hF'L : ∀ x ∈ F', x ∈ L := fun x hx =>
        (hF' x hx).elim (hnL x) (hflatL x)
      have hdropLt : ((a :: as).drop B).length < (a :: as).length := by
        simp only [List.length_drop, List.length_cons]; omega
      exact ih V' ((a :: as).drop B) F' hV'L hdropL hF'L (by omega)

end TF.PLoopProof

/-- **Refinement to `TF.PLoopProof.runW`**: whenever `runDriver` finishes with zero violations,
there is a finished run of `runW` (for any batch size `B > 0`) visiting the exact same key set
as `res.table`, whose distinct cardinality equals `res.count`. -/
theorem driver_refines_runW {K : Type} [PRec K] [PRecLaws K] [DecidableEq K]
    (step : K → List K) (chk : K → Bool)
    (foldSucc : K → Search K → (Search K → K → Search K) → Search K)
    (hfold : ∀ (s : K) (a : Search K), foldSucc s a visit = (step s).foldl visit a)
    (init : Array K) (capBits fuel B : Nat) (hB : 0 < B) (res : DriverResult)
    (hr : runDriver foldSucc chk capBits fuel init = some res)
    (hv0 : res.violations = 0) :
    ∃ (fuel' : Nat) (V0 F0 W : List K),
      start (S := List K) init.toList = some (V0, F0) ∧
      runW (S := List K) step chk B fuel' V0 F0 [] = Result.done W ∧
      (∀ k, VSet.Mem W k ↔ Tbl.Mem K res.table k) ∧
      (∃ L : List K, L.Nodup ∧ (∀ k, k ∈ L ↔ VSet.Mem W k) ∧ res.count = L.length) := by
  let keySys : Sys K := { init := init.toList, succ := step }
  let idImpl : Impl keySys step chk (fun k => chk k = true) :=
    { R := Eq
      step_fwd := fun _ _ hR _ k' hk' => by subst hR; exact ⟨k', hk', rfl⟩
      step_bwd := fun _ _ hR _ t ht => by subst hR; exact ⟨t, ht, rfl⟩
      chk_spec := fun _ _ hR hc => by subst hR; exact hc }
  obtain ⟨_, ⟨L, hLnd, hLmem, hLcnt, _, _⟩, hsound, _⟩ :=
    driver_sound idImpl foldSucc hfold init
      (fun k hk => ⟨k, hk, rfl⟩) (fun s hs => ⟨s, hs, rfl⟩)
      capBits fuel res hr
  obtain ⟨hreach_to, hmem_to, hgood⟩ := hsound hv0
  have hclosed : ∀ k ∈ L, chk k = true ∧ ∀ k' ∈ step k, k' ∈ L := by
    intro k hk
    have htm : Tbl.Mem K res.table k := (hLmem k).mp hk
    obtain ⟨s, hs, hsk⟩ := hmem_to k htm
    subst hsk
    refine ⟨hgood s hs, fun k' hk' => ?_⟩
    obtain ⟨k'', hk'', hkk⟩ := hreach_to k' (Reach.step s k' hs hk')
    subst hkk
    exact (hLmem k').mpr hk''
  have hinitL : ∀ k ∈ init.toList, k ∈ L := by
    intro k hk
    obtain ⟨k', hk', hkk⟩ := hreach_to k (Reach.init k hk)
    subst hkk
    exact (hLmem k).mpr hk'
  obtain ⟨V0, F0, hstart, hV0, hF0, _⟩ :=
    TF.PLoopProof.merge_listVSet_progress L hLnd init.toList [] [] hinitL
  have hV0L : ∀ x ∈ V0, x ∈ L := fun x hx => by
    rcases (hV0 x).mp hx with h | h
    · simp at h
    · exact hinitL x h
  have hF0L : ∀ x ∈ F0, x ∈ L := fun x hx => by
    rcases hF0 x hx with h | h
    · simp at h
    · exact hinitL x h
  let fuel' := 2 * (L.filter (fun x => decide (x ∉ V0))).length + 2 * ([] : List K).length + F0.length
  obtain ⟨W, hrunW, hWL⟩ :=
    TF.PLoopProof.runW_listVSet_terminates step chk B hB L hLnd hclosed
      fuel' V0 F0 [] hV0L hF0L (fun _ h => by simp at h) (Nat.le_refl _)
  obtain ⟨hW_reach, _, _⟩ :=
    runW_sound (S := List K) idImpl init.toList
      (fun k hk => ⟨k, hk, rfl⟩) (fun s hs => ⟨s, hs, rfl⟩)
      B fuel' V0 F0 hstart W hrunW
  have hWmem : ∀ k, VSet.Mem W k ↔ Tbl.Mem K res.table k := by
    intro k
    constructor
    · intro hkW
      exact (hLmem k).mp (hWL k hkW)
    · intro htm
      obtain ⟨s, hs, rfl⟩ := hmem_to k htm
      obtain ⟨k', hk', rfl⟩ := hW_reach s hs
      exact hk'
  exact ⟨fuel', V0, F0, W, hstart, hrunW, hWmem,
    ⟨L, hLnd, fun k => (hLmem k).trans (hWmem k).symm, hLcnt⟩⟩
