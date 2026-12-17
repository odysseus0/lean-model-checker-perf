namespace Peterson

/-- Summary counts produced by breadth-first state-space exploration. -/
structure CheckResult where
  n : Nat
  states : Nat
  transitions : Nat
  violations : Nat
  deriving Repr, BEq, DecidableEq

/-- Format result in the required output format. -/
def CheckResult.toOutputLine (r : CheckResult) : String :=
  s!"n={r.n} states={r.states} transitions={r.transitions} violations={r.violations}"

/-- Process program counters for Peterson's filter lock. -/
def pcIdle : Nat := 0
def pcAnnounce : Nat := 1
def pcWait : Nat := 2
def pcCritical : Nat := 3

/-- Direct explicit-state representation of Peterson's filter lock for arbitrary N >= 2. -/
structure GenericState where
  pc : Array Nat
  level : Array Nat
  victim : Array Nat
  deriving Repr, BEq, Hashable

namespace GenericState

/-- The unique initial state: all pc, level, and victim entries are 0. -/
def initial (n : Nat) : GenericState :=
  let zeros := Array.replicate n 0
  { pc := zeros, level := zeros, victim := zeros }

/-- Mutual exclusion is violated iff at least two processes are in the critical section (`pc = 3`). -/
def isViolation (s : GenericState) : Bool := Id.run do
  let mut criticalCount : Nat := 0
  for p in s.pc do
    if p == pcCritical then
      criticalCount := criticalCount + 1
      if criticalCount >= 2 then
        return true
  return false

/-- Returns true iff some process `k != i` has `level[k] >= l`. -/
def existsOtherAtOrAbove (s : GenericState) (i l : Nat) : Bool := Id.run do
  for k in [:s.level.size] do
    if k != i && s.level[k]! >= l then
      return true
  return false

/-- Take the enabled step of process `i`, or `none` if process `i` is blocked. -/
def stepProcess (n : Nat) (s : GenericState) (i : Nat) : Option GenericState :=
  match s.pc[i]! with
  | 0 =>
    some { s with
      level := s.level.set! i 1
      pc := s.pc.set! i pcAnnounce
    }
  | 1 =>
    let l := s.level[i]!
    some { s with
      victim := s.victim.set! l i
      pc := s.pc.set! i pcWait
    }
  | 2 =>
    let l := s.level[i]!
    if s.victim[l]! == i && s.existsOtherAtOrAbove i l then
      none
    else if l == n - 1 then
      some { s with pc := s.pc.set! i pcCritical }
    else
      some { s with
        level := s.level.set! i (l + 1)
        pc := s.pc.set! i pcAnnounce
      }
  | _ =>
    some { s with
      pc := s.pc.set! i pcIdle
      level := s.level.set! i 0
    }

/-- Collect all enabled successor states from `s`, one per unblocked process. -/
def nextStates (n : Nat) (s : GenericState) : Array GenericState := Id.run do
  let mut out : Array GenericState := Array.mkEmpty n
  for i in [:n] do
    if let some s' := s.stepProcess n i then
      out := out.push s'
  return out

end GenericState

end Peterson
