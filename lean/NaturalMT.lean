import Counters
import Std.Data.HashSet
open Std

structure State where
  pc : Array Nat
  level : Array Nat
  victim : Array Nat
  deriving BEq, Hashable

def initState (n : Nat) : State :=
  { pc := Array.replicate n 0, level := Array.replicate n 0, victim := Array.replicate n 0 }

def successors (n : Nat) (s : State) : Array State := Id.run do
  let mut out := #[]
  for i in [0:n] do
    match s.pc[i]! with
    | 0 => out := out.push { s with pc := s.pc.set! i 1, level := s.level.set! i 1 }
    | 1 =>
      let l := s.level[i]!
      out := out.push { s with pc := s.pc.set! i 2, victim := s.victim.set! l i }
    | 2 =>
      let l := s.level[i]!
      let conflict := (List.range n).any fun k => k != i && s.level[k]! >= l
      if conflict && s.victim[l]! == i then
        pure ()
      else if l == n - 1 then
        out := out.push { s with pc := s.pc.set! i 3 }
      else
        out := out.push { s with pc := s.pc.set! i 1, level := s.level.set! i (l + 1) }
    | _ => out := out.push { s with pc := s.pc.set! i 0, level := s.level.set! i 0 }
  return out

def violates (s : State) : Bool := (s.pc.filter (· == 3)).size > 1

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!
  let t0 ← Counters.start
  let init := initState n
  let mut seen : HashSet State := (HashSet.emptyWithCapacity 1024).insert init
  let mut frontier : Array State := #[init]
  let mut transitions := 0
  let mut violations := 0
  while !frontier.isEmpty do
    let mut next := #[]
    for s in frontier do
      if violates s then violations := violations + 1
      for t in successors n s do
        transitions := transitions + 1
        let t ← Runtime.markMultiThreaded t
        if !seen.contains t then
          seen := seen.insert t
          next := next.push t
    frontier := next
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={seen.size} transitions={transitions} violations={violations} time={dt}s ns_per_state={dt * 1e9 / seen.size.toFloat}"
