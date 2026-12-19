import Counters
import PackedDriver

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

@[inline] def mix (x : UInt64) : UInt64 :=
  let h := x * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

private theorem uint64_add_one_sub_lt {k n : UInt64} (h : k < n) :
    n.toNat - (k + 1).toNat < n.toNat - k.toNat := by
  have hk : k.toNat < n.toNat := h
  have hn : n.toNat < 2 ^ 64 := n.toBitVec.isLt
  have h1 : (k + 1).toNat = k.toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  omega

def conflict (n : UInt64) (s : PackedState) (i l k : UInt64) : Bool :=
  if h : k < n then
    if k != i && s.level k >= l then true
    else conflict n s i l (k + 1)
  else false
termination_by n.toNat - k.toNat
decreasing_by exact uint64_add_one_sub_lt h

def critCount (n : UInt64) (s : PackedState) (i acc : UInt64) : UInt64 :=
  if h : i < n then
    critCount n s (i + 1) (if s.pc i == 3 then acc + 1 else acc)
  else acc
termination_by n.toNat - i.toNat
decreasing_by exact uint64_add_one_sub_lt h

@[inline] def petersonChk (n : UInt64) (s : PackedState) : Bool :=
  critCount n s 0 0 ≤ 1

@[specialize] def expandFold {β : Type} (n : UInt64) (s : PackedState) (i : UInt64)
    (a : β) (f : β → PackedState → β) : β :=
  if h : i < n then
    let pc := s.pc i
    let a :=
      if pc == 0 then f a ((s.setLevel i 1).setPc i 1)
      else if pc == 1 then
        let l := s.level i
        f a ((s.setVictim n l i).setPc i 2)
      else if pc == 2 then
        let l := s.level i
        if conflict n s i l 0 && s.victim n l == i then a
        else if l == n - 1 then f a (s.setPc i 3)
        else f a ((s.setLevel i (l + 1)).setPc i 1)
      else f a ((s.setLevel i 0).setPc i 0)
    expandFold n s (i + 1) a f
  else a
termination_by n.toNat - i.toNat
decreasing_by exact uint64_add_one_sub_lt h

def petersonSuccsGo (n : UInt64) (s : PackedState) (i : UInt64) : List PackedState :=
  if h : i < n then
    let pc := s.pc i
    let rest := petersonSuccsGo n s (i + 1)
    if pc == 0 then ((s.setLevel i 1).setPc i 1) :: rest
    else if pc == 1 then
      let l := s.level i
      ((s.setVictim n l i).setPc i 2) :: rest
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l 0 && s.victim n l == i then rest
      else if l == n - 1 then (s.setPc i 3) :: rest
      else ((s.setLevel i (l + 1)).setPc i 1) :: rest
    else ((s.setLevel i 0).setPc i 0) :: rest
  else []
termination_by n.toNat - i.toNat
decreasing_by exact uint64_add_one_sub_lt h

def petersonSuccs (n : UInt64) (s : PackedState) : List PackedState :=
  petersonSuccsGo n s 0

theorem expandFold_eq_foldl {β : Type} (n : UInt64) (s : PackedState) (i : UInt64)
    (a : β) (f : β → PackedState → β) :
    expandFold n s i a f = (petersonSuccsGo n s i).foldl f a := by
  suffices ∀ m (i : UInt64) (a : β), n.toNat - i.toNat = m →
      expandFold n s i a f = (petersonSuccsGo n s i).foldl f a from this _ i a rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro i a hm
    rw [expandFold, petersonSuccsGo]
    split
    · rename_i h
      have hlt : n.toNat - (i + 1).toNat < m := by rw [← hm]; exact uint64_add_one_sub_lt h
      have hrec := fun a' => ih _ hlt (i + 1) a' rfl
      dsimp only
      split
      · simp only [List.foldl_cons]; exact hrec _
      · split
        · simp only [List.foldl_cons]; exact hrec _
        · split
          · split
            · exact hrec _
            · split <;> (simp only [List.foldl_cons]; exact hrec _)
          · simp only [List.foldl_cons]; exact hrec _
    · rfl

theorem petersonFold_eq_foldl {β : Type} (n : UInt64) (s : PackedState)
    (a : β) (f : β → PackedState → β) :
    expandFold n s 0 a f = (petersonSuccs n s).foldl f a :=
  expandFold_eq_foldl n s 0 a f

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let t0 ← Counters.start
  let init : PackedState := ⟨0⟩
  let fuel := 1 <<< 30
  let some res :=
    TF.PLoop.runDriver (fun s a f => expandFold n s 0 a f) (petersonChk n) capBits fuel #[init]
    | throw (IO.userError "table full or fuel exhausted")
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={res.count} transitions={res.transitions} violations={res.violations} time={dt}s ns_per_state={dt * 1e9 / res.count.toFloat}"
