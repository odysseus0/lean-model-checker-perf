import PetersonModel
import PackedLoopTable

/-! # Peterson filter lock soundness against `PackedLoopTable`

Instantiates `TF.PLoopProof.runW_sound` and `TF.PLoopProof.run_sound` on the shared
model refinement `petersonImpl` / `petersonImplP` (`PetersonModel.lean`) with this
package's verified `ByteArray` table (`TF.PLoop.tblVSet` and `TF.PLoop.shardVSet`). -/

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
