import Std

/-! # Packed loop: soundness against an abstract visited set

The level-synchronous loop of `PackedLoop.lean`, stated purely: a level's expansion is the
concatenation of the per-record successors (the `Task.spawn` over chunks is that map), the merge
inserts each successor and collects it as the next frontier when the insert says it was new, and
the loop takes fuel and answers `done` only on an empty frontier. The visited set is an abstract
interface `VSet`, stated against the set it represents: `abs` maps a table to its set of keys
(`K → Prop`, definitionally Mathlib's `Set K`; for the packed table, "some slot holds the key", no
lookup assumed to find it), `abs empty` is empty, `abs` after an insert is the old set plus the key
(Hoare's abstraction function, commuting with each operation), and an insert of a key not in the
set says "new". `Mem`, `not_mem_empty` and `mem_insert` are derived from these. A table that
sometimes re-inserts a key therefore stays sound (it only does wasted work); an insert may also
fail (`none`), which the loop answers as `fuelOut`, never as "no violation".

Conclusions (no `sorry`, no axioms): if the loop answers `done V`, then reachable states are
exactly the states whose key is a member of `V`, and every reachable state is `good` (what the fused
check establishes). This weak-interface proof does not cover the exact printed count (a
duplicate-free list of the reachable states whose length is the printed number of states), which
is proved separately once table lookup completeness is available (`PackedDriverProof`). -/

namespace TF.PLoopProof

class VSet (S K : Type) where
  empty : S
  abs : S → K → Prop
  insert : S → K → Option (S × Bool)
  abs_empty : abs empty = fun _ => False
  abs_insert : ∀ s k s' b, insert s k = some (s', b) → abs s' = fun j => abs s j ∨ j = k
  new_of_not_mem : ∀ s k s' b, insert s k = some (s', b) → ¬ abs s k → b = true

variable {S K : Type} [VSet S K]

def VSet.Mem (s : S) (k : K) : Prop := VSet.abs s k

theorem VSet.not_mem_empty (k : K) : ¬ VSet.Mem (VSet.empty K : S) k := by
  unfold VSet.Mem; rw [VSet.abs_empty]; exact id

theorem VSet.mem_insert (s : S) (k : K) (s' : S) (b : Bool) (j : K) (h : VSet.insert s k = some (s', b)) :
    VSet.Mem s' j ↔ VSet.Mem s j ∨ j = k := by
  unfold VSet.Mem; rw [VSet.abs_insert s k s' b h]

theorem VSet.new_of_not_mem' (s : S) (k : K) (s' : S) (b : Bool) (h : VSet.insert s k = some (s', b))
    (hn : ¬ VSet.Mem s k) : b = true := VSet.new_of_not_mem s k s' b h hn

/-- Insert each key; collect those the insert reports new. `none`: an insert failed. -/
def merge : S → List K → List K → Option (S × List K)
  | V, F, [] => some (V, F)
  | V, F, k :: ks =>
    match VSet.insert V k with
    | none => none
    | some (V', b) => merge V' (if b then k :: F else F) ks

/-- What a merge of the keys `ks` into `V` with pending `F` promises, however it is carried out (one
by one, or shard by shard in parallel): the members are the old ones and `ks`; what it collected is
among `F` and `ks`, contains `F`, and contains every key of `ks` that was not a member. -/
def MergeOK (V : S) (F ks : List K) (V' : S) (F' : List K) : Prop :=
  (∀ j, VSet.Mem V' j ↔ VSet.Mem V j ∨ j ∈ ks) ∧
  (∀ j, j ∈ F' → j ∈ F ∨ j ∈ ks) ∧
  (∀ j, j ∈ F → j ∈ F') ∧
  (∀ j, j ∈ ks → ¬ VSet.Mem V j → j ∈ F')

theorem merge_spec : ∀ (ks : List K) (V : S) (F : List K) (V' : S) (F' : List K),
    merge V F ks = some (V', F') → MergeOK V F ks V' F' := by
  intro ks
  induction ks with
  | nil =>
    intro V F V' F' h
    simp only [merge, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    unfold MergeOK
    exact ⟨fun j => by simp, fun j hj => Or.inl hj, fun j hj => hj, fun j hj => by simp at hj⟩
  | cons k ks ih =>
    intro V F V' F' h
    simp only [merge] at h
    cases hi : VSet.insert V k with
    | none => rw [hi] at h; cases h
    | some p =>
      obtain ⟨V1, b⟩ := p
      rw [hi] at h
      simp only at h
      obtain ⟨ha, hb, hc, hd⟩ := ih V1 _ V' F' h
      unfold MergeOK
      have hm : ∀ j, VSet.Mem V1 j ↔ VSet.Mem V j ∨ j = k := fun j => VSet.mem_insert V k V1 b j hi
      have hFF : ∀ j, j ∈ F → j ∈ (if b then k :: F else F) := by
        intro j hj; cases b <;> simp [hj]
      refine ⟨fun j => ?_, fun j hj => ?_, fun j hj => hc j (hFF j hj), fun j hj hnm => ?_⟩
      · rw [ha, hm]; simp only [List.mem_cons]; exact or_assoc
      · rcases hb j hj with h1 | h1
        · cases b
          · exact Or.inl (by simpa using h1)
          · simp only [ite_true, List.mem_cons] at h1
            rcases h1 with rfl | h1
            · exact Or.inr (List.mem_cons_self)
            · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rcases List.mem_cons.mp hj with rfl | hj'
        · have hbt := VSet.new_of_not_mem V j V1 b hi hnm
          subst hbt
          exact hc j (by simp)
        · by_cases hjk : j = k
          · subst hjk
            have hbt := VSet.new_of_not_mem V j V1 b hi hnm
            subst hbt
            exact hc j (by simp)
          · refine hd j hj' (fun hM => ?_)
            rcases (hm j).mp hM with h1 | h1
            · exact hnm h1
            · exact hjk h1

/-- One level: the successors of the whole frontier (the concatenation of the chunks' results), merged. -/
def level (step : K → List K) (V : S) (front : List K) : Option (S × List K) :=
  merge V [] (front.flatMap step)

inductive Result (S : Type) where
  | done (V : S)
  | violation
  | fuelOut

/-- The loop. `chk k` is the fused check of a record. `fuelOut` is never an answer of "no violation". -/
def run (step : K → List K) (chk : K → Bool) : Nat → S → List K → Result S
  | 0, V, front => if front.isEmpty then .done V else .fuelOut
  | n + 1, V, front =>
    if front.isEmpty then .done V
    else if front.all chk then
      match level step V front with
      | none => .fuelOut
      | some r => run step chk n r.1 r.2
    else .violation

/-- The start: the initial keys merged into the empty set. -/
def start (init : List K) : Option (S × List K) := merge (VSet.empty K : S) [] init

/-- A system over states with an encoding into keys. -/
structure Sys (σ : Type) where
  init : List σ
  succ : σ → List σ

inductive Reach {σ : Type} (sys : Sys σ) : σ → Prop
  | init (s) : s ∈ sys.init → Reach sys s
  | step (s s') : Reach sys s → s' ∈ sys.succ s → Reach sys s'

/-- What the loop's records mean, as a relation `R s k` ("the record `k` represents the state `s`")
and not as an encoding function: a record the packed step produced need not be the canonical
encoding of its state, and a state may have more than one record. The step on records
(`step`) lists, for a record that passes `chk`, records of exactly the successors of the states it
represents; and `chk` passing says the state is good. -/
structure Impl {σ K : Type} (sys : Sys σ) (step : K → List K) (chk : K → Bool) (good : σ → Prop) where
  R : σ → K → Prop
  step_fwd : ∀ s k, R s k → chk k = true → ∀ k' ∈ step k, ∃ t ∈ sys.succ s, R t k'
  step_bwd : ∀ s k, R s k → chk k = true → ∀ t ∈ sys.succ s, ∃ k' ∈ step k, R t k'
  chk_spec : ∀ s k, R s k → chk k = true → good s

/-- The loop invariant after a level. -/
structure Inv {σ : Type} (sys : Sys σ) (step : K → List K) (chk : K → Bool) (R : σ → K → Prop)
    (V : S) (F : List K) : Prop where
  i1 : ∀ k, VSet.Mem V k → ∃ s, Reach sys s ∧ R s k
  i2 : ∀ k, VSet.Mem V k → k ∉ F → chk k = true ∧ ∀ k' ∈ step k, VSet.Mem V k'
  i3 : ∀ k ∈ F, VSet.Mem V k
  i0 : ∀ s ∈ sys.init, ∃ k, VSet.Mem V k ∧ R s k

theorem start_inv {σ : Type} (sys : Sys σ) (step : K → List K) (chk : K → Bool) (R : σ → K → Prop)
    (init : List K) (h1 : ∀ k ∈ init, ∃ s ∈ sys.init, R s k) (h0 : ∀ s ∈ sys.init, ∃ k ∈ init, R s k)
    (V0 : S) (F0 : List K)
    (h : MergeOK (VSet.empty K : S) [] init V0 F0) : Inv sys step chk R V0 F0 := by
  obtain ⟨ha, hb, _, hd⟩ := h
  refine ⟨fun k hk => ?_, fun k hk hnF => ?_, fun k hk => ?_, fun s hs => ?_⟩
  · rcases (ha k).mp hk with h | h
    · exact absurd h (VSet.not_mem_empty k)
    · obtain ⟨s, hs, hR⟩ := h1 k h
      exact ⟨s, Reach.init s hs, hR⟩
  · exfalso; apply hnF
    rcases (ha k).mp hk with h | h
    · exact absurd h (VSet.not_mem_empty k)
    · exact hd k h (VSet.not_mem_empty k)
  · rcases hb k hk with h | h
    · simp at h
    · exact (ha k).mpr (Or.inr h)
  · obtain ⟨k, hk, hR⟩ := h0 s hs
    exact ⟨k, (ha k).mpr (Or.inr hk), hR⟩

/-- One batch `C` of the pending records `C ++ R ++ N` preserves the invariant, given that every
record of `C` passes the check; the new frontier is `R` and what the merge collected after `N`. -/
theorem batch_inv {σ : Type} {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) {V : S} {C R N : List K}
    (h : Inv sys step chk I.R V (C ++ R ++ N)) (hall : ∀ k ∈ C, chk k = true)
    {V' : S} {F' : List K} (hm : MergeOK V N (C.flatMap step) V' F') :
    Inv sys step chk I.R V' (R ++ F') := by
  obtain ⟨hA, hB, hB', hC'⟩ := hm
  have hV : ∀ j, VSet.Mem V j → VSet.Mem V' j := fun j hj => (hA j).mpr (Or.inl hj)
  have hC : ∀ k ∈ C, VSet.Mem V k := fun k hk => h.i3 k (by simp [hk])
  refine ⟨fun j hj => ?_, fun j hj hnF => ?_, fun j hj => ?_, fun s hs => ?_⟩
  · rcases (hA j).mp hj with hj | hj
    · exact h.i1 j hj
    · obtain ⟨k, hkC, hjk⟩ := List.mem_flatMap.mp hj
      obtain ⟨s, hs, hR⟩ := h.i1 k (hC k hkC)
      obtain ⟨t, ht, hRt⟩ := I.step_fwd s k hR (hall k hkC) j hjk
      exact ⟨t, Reach.step s t hs ht, hRt⟩
  · simp only [List.mem_append, not_or] at hnF
    by_cases hjV : VSet.Mem V j
    · by_cases hjC : j ∈ C
      · exact ⟨hall j hjC, fun k' hk' => (hA k').mpr (Or.inr (List.mem_flatMap.mpr ⟨j, hjC, hk'⟩))⟩
      · have hjN : j ∉ N := fun hN => hnF.2 (hB' j hN)
        obtain ⟨c, hc⟩ := h.i2 j hjV (by simp [hjC, hnF.1, hjN])
        exact ⟨c, fun k' hk' => hV _ (hc k' hk')⟩
    · exfalso
      apply hnF.2
      exact hC' j (((hA j).mp hj).resolve_left hjV) hjV
  · simp only [List.mem_append] at hj
    rcases hj with hj | hj
    · exact hV _ (h.i3 j (by simp [hj]))
    · rcases hB j hj with h' | h'
      · exact hV _ (h.i3 j (by simp [h']))
      · exact (hA j).mpr (Or.inr h')
  · obtain ⟨k, hk, hR⟩ := h.i0 s hs
    exact ⟨k, hV _ hk, hR⟩

/-- One level is a batch of the whole frontier. -/
theorem level_inv {σ : Type} {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) {V : S} {F : List K}
    (h : Inv sys step chk I.R V F) (hall : ∀ k ∈ F, chk k = true) {V' : S} {F' : List K}
    (hl : level step V F = some (V', F')) : Inv sys step chk I.R V' F' := by
  have := batch_inv (C := F) (R := []) (N := []) I (by simpa using h) hall (merge_spec _ _ _ _ _ hl)
  simpa using this

theorem run_inv {σ : Type} {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) :
    ∀ (n : Nat) (V : S) (F : List K), Inv sys step chk I.R V F → ∀ W,
      run step chk n V F = Result.done W → Inv sys step chk I.R W [] := by
  intro n
  induction n with
  | zero =>
    intro V F h W hr
    simp only [run] at hr
    split at hr
    · rename_i he
      have : F = [] := List.isEmpty_iff.mp he
      cases hr; subst this; exact h
    · cases hr
  | succ n ih =>
    intro V F h W hr
    simp only [run] at hr
    split at hr
    · rename_i he
      have : F = [] := List.isEmpty_iff.mp he
      cases hr; subst this; exact h
    · split at hr
      · rename_i hall
        cases hl : level step V F with
        | none => rw [hl] at hr; cases hr
        | some r =>
          rw [hl] at hr
          exact ih _ _ (level_inv I h (fun k hk => List.all_eq_true.mp hall k hk) hl) W hr
      · cases hr

/-- The conclusions from the invariant with nothing pending: every reachable state is represented
by a member, every member represents a reachable state, and every reachable state is good. -/
theorem sound_of_inv {σ : Type} {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (W : S) (hI : Inv sys step chk I.R W []) :
    (∀ s, Reach sys s → ∃ k, VSet.Mem W k ∧ I.R s k) ∧ (∀ k, VSet.Mem W k → ∃ s, Reach sys s ∧ I.R s k) ∧
      (∀ s, Reach sys s → good s) := by
  have hreach : ∀ s, Reach sys s → ∃ k, VSet.Mem W k ∧ I.R s k := by
    intro s hs
    induction hs with
    | init s hs => exact hI.i0 s hs
    | step s s' _ hs' ih =>
      obtain ⟨k, hk, hR⟩ := ih
      obtain ⟨hc, hsucc⟩ := hI.i2 _ hk (by simp)
      obtain ⟨k', hk', hR'⟩ := I.step_bwd s k hR hc s' hs'
      exact ⟨k', hsucc _ hk', hR'⟩
  refine ⟨hreach, hI.i1, fun s hs => ?_⟩
  obtain ⟨k, hk, hR⟩ := hreach s hs
  exact I.chk_spec s k hR ((hI.i2 _ hk (by simp)).1)

/-- **The loop's soundness** (level-synchronous form). -/
theorem run_sound {σ : Type} {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (init : List K) (h1 : ∀ k ∈ init, ∃ s ∈ sys.init, I.R s k)
    (h0 : ∀ s ∈ sys.init, ∃ k ∈ init, I.R s k)
    (fuel : Nat) (V0 : S) (F0 : List K) (hs : start (S := S) init = some (V0, F0)) (W : S)
    (hr : run step chk fuel V0 F0 = Result.done W) :
    (∀ s, Reach sys s → ∃ k, VSet.Mem W k ∧ I.R s k) ∧ (∀ k, VSet.Mem W k → ∃ s, Reach sys s ∧ I.R s k) ∧
      (∀ s, Reach sys s → good s) :=
  sound_of_inv I W (run_inv I fuel _ _ (start_inv sys step chk I.R init h1 h0 V0 F0 (merge_spec _ _ _ _ _ hs)) W hr)

/-! ## The loop as the code runs it: batches inside a level

The code expands a level in batches of `B` frontier records and merges after each, collecting the
new keys into the next frontier (`rest` is the unprocessed part of the current level, `next` the
collected new keys). Same invariant with pending = `rest ++ next`. -/

/-- One level's batches, then the next level; `fuelOut` unless both are empty. -/
def runW (step : K → List K) (chk : K → Bool) (B : Nat) : Nat → S → List K → List K → Result S
  | 0, V, rest, next => if rest.isEmpty && next.isEmpty then .done V else .fuelOut
  | n + 1, V, rest, next =>
    if rest.isEmpty then (if next.isEmpty then .done V else runW step chk B n V next [])
    else if (rest.take B).all chk then
      match merge V next ((rest.take B).flatMap step) with
      | none => .fuelOut
      | some r => runW step chk B n r.1 (rest.drop B) r.2
    else .violation

theorem runW_inv {σ : Type} {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (B : Nat) :
    ∀ (n : Nat) (V : S) (rest next : List K), Inv sys step chk I.R V (rest ++ next) → ∀ W,
      runW step chk B n V rest next = Result.done W → Inv sys step chk I.R W [] := by
  intro n
  induction n with
  | zero =>
    intro V rest next h W hr
    simp only [runW] at hr
    split at hr
    · rename_i he
      simp only [Bool.and_eq_true, List.isEmpty_iff] at he
      cases hr; rw [he.1, he.2] at h; simpa using h
    · cases hr
  | succ n ih =>
    intro V rest next h W hr
    simp only [runW] at hr
    split at hr
    · rename_i he
      have hr0 : rest = [] := List.isEmpty_iff.mp he
      split at hr
      · rename_i hn
        have : next = [] := List.isEmpty_iff.mp hn
        cases hr; rw [hr0, this] at h; simpa using h
      · exact ih V next [] (by simpa [hr0] using h) W hr
    · split at hr
      · rename_i hall
        have hsplit : rest = rest.take B ++ rest.drop B := (List.take_append_drop B rest).symm
        have h' : Inv sys step chk I.R V (rest.take B ++ rest.drop B ++ next) := by
          rw [← hsplit]; exact h
        cases hm : merge V next ((rest.take B).flatMap step) with
        | none => rw [hm] at hr; cases hr
        | some r =>
          rw [hm] at hr
          exact ih _ _ _ (batch_inv I h' (fun k hk => List.all_eq_true.mp hall k hk) (merge_spec _ _ _ _ _ hm)) W hr
      · cases hr

/-- **The loop's soundness, as the code runs it.** -/
theorem runW_sound {σ : Type} {sys : Sys σ} {step : K → List K} {chk : K → Bool} {good : σ → Prop}
    (I : Impl sys step chk good) (init : List K) (h1 : ∀ k ∈ init, ∃ s ∈ sys.init, I.R s k)
    (h0 : ∀ s ∈ sys.init, ∃ k ∈ init, I.R s k) (B fuel : Nat)
    (V0 : S) (F0 : List K) (hs : start (S := S) init = some (V0, F0)) (W : S)
    (hr : runW step chk B fuel V0 F0 [] = Result.done W) :
    (∀ s, Reach sys s → ∃ k, VSet.Mem W k ∧ I.R s k) ∧ (∀ k, VSet.Mem W k → ∃ s, Reach sys s ∧ I.R s k) ∧
      (∀ s, Reach sys s → good s) :=
  sound_of_inv I W (runW_inv I B fuel _ _ [] (by simpa using start_inv sys step chk I.R init h1 h0 V0 F0 (merge_spec _ _ _ _ _ hs)) W hr)

/-- Fuel-out is never "done". -/
theorem fuelOut_ne_done (step : K → List K) (chk : K → Bool) (V : S) (F : List K) (W : S) :
    run step chk 0 V F = Result.done W → F = [] := by
  simp only [run]
  split
  · rename_i he; intro h; exact List.isEmpty_iff.mp he
  · intro h; cases h

/-- The interface is satisfiable (so the theorems are not vacuous): a list of the inserted keys. -/
instance listVSet (K : Type) [DecidableEq K] : VSet (List K) K where
  empty := []
  abs s k := k ∈ s
  insert s k := some (k :: s, decide (k ∉ s))
  abs_empty := by funext k; simp
  abs_insert := by
    intro s k s' b h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    funext j; simp [or_comm]
  new_of_not_mem := by
    intro s k s' b h hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using hn


/-- Transport an `Impl` along extensionally equivalent `step'` and `chk'`.
Useful when a fast fold visits the same successors as `step` in a different order. -/
def Impl.of_equiv {σ K : Type} {sys : Sys σ}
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

end TF.PLoopProof
