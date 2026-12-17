import Std.Data.HashSet
import Peterson.Model
import Peterson.Packed

namespace Peterson

/--
Breadth-first explicit-state model checker using `GenericState` and `Std.HashSet`.
Works for arbitrary `n >= 2`.
-/
def checkGeneric (n : Nat) : CheckResult := Id.run do
  let init := GenericState.initial n
  let mut visited : Std.HashSet GenericState := Std.HashSet.emptyWithCapacity 1024
  visited := visited.insert init

  let mut frontier : Array GenericState := #[init]
  let mut nextFrontier : Array GenericState := #[]
  let mut transitions : Nat := 0
  let mut violations : Nat := 0

  while !frontier.isEmpty do
    for s in frontier do
      if s.isViolation then
        violations := violations + 1
      for s' in s.nextStates n do
        transitions := transitions + 1
        if !visited.contains s' then
          visited := visited.insert s'
          nextFrontier := nextFrontier.push s'
    let recycled := frontier.shrink 0
    frontier := nextFrontier
    nextFrontier := recycled

  return {
    n := n
    states := visited.size
    transitions := transitions
    violations := violations
  }

/--
Run the breadth-first explicit-state model checker for Peterson's filter lock
with `n` processes (`n >= 2`). Uses the bit-packed engine when the state fits
in 62 bits (`2 <= n <= 7`) and falls back to `checkGeneric` for larger `n`.
-/
def check (n : Nat) : CheckResult :=
  match PackedLayout.ofNat? n with
  | some layout => layout.checkBFS
  | none => checkGeneric n

end Peterson
