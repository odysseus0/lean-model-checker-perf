import PackedLoop

/-! # Total array-based BFS driver over `TF.PLoop.Tbl`

Executable BFS driver with no `partial` functions, preserving the flat byte table,
array frontier, and unboxed successor folding of `PackedProved.lean`.
Soundness (`driver_sound`) is proved in `PackedDriverProof.lean` generically for
any `TF.PLoopProof.Impl`. -/

namespace TF.PLoop

/-- Mutable-by-uniqueness search accumulator threaded through `visit`, `level`, and `bfs`.
`full` is sticky and represents table overflow (`Tbl.insert` returning `none`). -/
inductive Search (K : Type) where
  | ok (table : Tbl) (next : Array K) (count : Nat) (transitions : Nat)
  | full
  deriving Inhabited

/-- Final result of a completed BFS run. -/
structure DriverResult where
  table : Tbl
  count : Nat
  transitions : Nat
  violations : Nat

/-- Insert one successor `t` into the search state. Destructures `a` first so `table`,
`next`, and the `Search.ok` constructor stay uniquely owned for in-place updates. -/
@[inline] def visit {K : Type} [PRec K] (a : Search K) (t : K) : Search K :=
  match a with
  | .full => .full
  | .ok table next count transitions =>
    match table.insert t with
    | none => .full
    | some (table, isNew) =>
      let next := if isNew then next.push t else next
      let count := if isNew then count + 1 else count
      .ok table next count (transitions + 1)

/-- Insert one initial state `k` (does not increment `transitions`). -/
@[inline] def visitInit {K : Type} [PRec K] (a : Search K) (k : K) : Search K :=
  match a with
  | .full => .full
  | .ok table next count transitions =>
    match table.insert k with
    | none => .full
    | some (table, isNew) =>
      let next := if isNew then next.push k else next
      let count := if isNew then count + 1 else count
      .ok table next count transitions

/-- Expand all states in `frontier` from index `j` onward, counting states failing `chk`. -/
@[specialize] def level {K : Type} [PRec K]
    (foldSucc : K → Search K → (Search K → K → Search K) → Search K)
    (chk : K → Bool) (frontier : Array K) (j : Nat) (a : Search K) (viol : Nat) :
    Search K × Nat :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if chk s then viol else viol + 1
    level foldSucc chk frontier (j + 1) (foldSucc s a visit) viol
  else (a, viol)
termination_by frontier.size - j
decreasing_by omega

/-- Level-synchronous BFS up to `fuel` levels. Returns `none` if any table insert failed
or if `fuel` runs out with a non-empty frontier. -/
@[specialize] def bfsLoop {K : Type} [PRec K]
    (foldSucc : K → Search K → (Search K → K → Search K) → Search K)
    (chk : K → Bool) : Nat → Array K → Search K → Nat → Option DriverResult
  | 0, frontier, a, viol =>
    match a with
    | .full => none
    | .ok table _ count transitions =>
      if frontier.isEmpty then some { table, count, transitions, violations := viol } else none
  | fuel + 1, frontier, a, viol =>
    match a with
    | .full => none
    | .ok table _ count transitions =>
      if frontier.isEmpty then
        some { table, count, transitions, violations := viol }
      else
        let (a, viol) := level foldSucc chk frontier 0 (.ok table #[] count transitions) viol
        match a with
        | .full => none
        | .ok table' front' count' transitions' =>
          bfsLoop foldSucc chk fuel front' (.ok table' #[] count' transitions') viol

/-- Full pure BFS driver: allocates an empty table of capacity `2 ^ capBits`
(clamped by `Tbl.empty`), inserts `init`, and runs `bfsLoop` for up to `fuel` levels.
Returns `none` on table overflow or fuel exhaustion. -/
@[specialize] def runDriver {K : Type} [PRec K]
    (foldSucc : K → Search K → (Search K → K → Search K) → Search K)
    (chk : K → Bool) (capBits fuel : Nat) (init : Array K) : Option DriverResult :=
  let a0 : Search K :=
    init.foldl visitInit (.ok (Tbl.empty (8 * PRec.nw K) (1 <<< capBits)) #[] 0 0)
  match a0 with
  | .full => none
  | .ok table front count transitions =>
    bfsLoop foldSucc chk fuel front (.ok table #[] count transitions) 0

end TF.PLoop
