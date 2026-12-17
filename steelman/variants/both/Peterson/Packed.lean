import Peterson.Model
import Peterson.CompactSet

namespace Peterson

/--
Bit-packed layout for Peterson's filter lock state in a single `UInt64`
(using at most 62 bits so states remain unboxed scalar `Nat`s in collections).

Layout:
- `pc[i]`     at bits `[2*i .. 2*i + 1]`
- `level[i]`  at bits `[levelBase + b*i .. levelBase + b*i + b - 1]`
- `victim[l]` at bits `[victimBase + b*l .. victimBase + b*l + b - 1]`
where `b = Nat.log2 (n - 1) + 1`.
-/
structure PackedLayout where
  n : Nat
  nMinus1 : UInt64
  bitsPerVal : UInt64
  valMask : UInt64
  levelBase : UInt64
  victimBase : UInt64
  totalBits : Nat
  deriving Repr

namespace PackedLayout

/-- Construct a `PackedLayout` if `n >= 2` and the full state fits in 62 bits (i.e. `2 <= n <= 7`). -/
def ofNat? (n : Nat) : Option PackedLayout :=
  if n < 2 then
    none
  else
    let b := Nat.log2 (n - 1) + 1
    let totalBits := 2 * n + 2 * b * n
    if totalBits <= 62 then
      let b64 := b.toUInt64
      some {
        n := n
        nMinus1 := (n - 1).toUInt64
        bitsPerVal := b64
        valMask := ((1 : UInt64) <<< b64) - 1
        levelBase := (2 * n).toUInt64
        victimBase := (2 * n + b * n).toUInt64
        totalBits := totalBits
      }
    else
      none

@[inline] def setField (s shift mask val : UInt64) : UInt64 :=
  (s &&& ~~~(mask <<< shift)) ||| (val <<< shift)

@[inline] def getVictim (layout : PackedLayout) (s l : UInt64) : UInt64 :=
  let shift := layout.victimBase + l * layout.bitsPerVal
  (s >>> shift) &&& layout.valMask

@[inline] def setVictim (layout : PackedLayout) (s l v : UInt64) : UInt64 :=
  let shift := layout.victimBase + l * layout.bitsPerVal
  setField s shift layout.valMask v

/-- Pass 1 as a tail-recursive loop: maximum level and how many processes attain it. -/
partial def maxLevelLoop (b valMask n : UInt64) (s : UInt64) (k lvlShift maxLevel maxCount : UInt64) : UInt64 × UInt64 :=
  if k == n then (maxLevel, maxCount) else
  let lvl := (s >>> lvlShift) &&& valMask
  if lvl > maxLevel then maxLevelLoop b valMask n s (k + 1) (lvlShift + b) lvl 1
  else if lvl == maxLevel then maxLevelLoop b valMask n s (k + 1) (lvlShift + b) maxLevel (maxCount + 1)
  else maxLevelLoop b valMask n s (k + 1) (lvlShift + b) maxLevel maxCount

structure Acc where
  visited : FlatStateSet
  next : Array Nat
  transitions : Nat

@[inline] def visit (s' : UInt64) (a : Acc) : Acc :=
  let ⟨visited, next, transitions⟩ := a
  let (visited, isNew) := visited.insertNew s'
  if isNew then ⟨visited, next.push s'.toNat, transitions + 1⟩
  else ⟨visited, next, transitions + 1⟩

/-- Pass 2 as a tail-recursive loop: fire every enabled process transition. -/
partial def stepLoop (layout : PackedLayout) (s maxLevel maxCount : UInt64)
    (i pcShift lvlShift critCount : UInt64) (a : Acc) : Acc × UInt64 :=
  if i == layout.n.toUInt64 then (a, critCount) else
  let valMask := layout.valMask
  let b := layout.bitsPerVal
  let pc := (s >>> pcShift) &&& 3
  if pc == 0 then
    stepLoop layout s maxLevel maxCount (i + 1) (pcShift + 2) (lvlShift + b) critCount
      (visit (setField (setField s lvlShift valMask 1) pcShift 3 1) a)
  else if pc == 1 then
    let l := (s >>> lvlShift) &&& valMask
    stepLoop layout s maxLevel maxCount (i + 1) (pcShift + 2) (lvlShift + b) critCount
      (visit (setField (layout.setVictim s l i) pcShift 3 2) a)
  else if pc == 2 then
    let l := (s >>> lvlShift) &&& valMask
    let blocked := layout.getVictim s l == i && (l < maxLevel || maxCount >= 2)
    if blocked then
      stepLoop layout s maxLevel maxCount (i + 1) (pcShift + 2) (lvlShift + b) critCount a
    else if l == layout.nMinus1 then
      stepLoop layout s maxLevel maxCount (i + 1) (pcShift + 2) (lvlShift + b) critCount
        (visit (setField s pcShift 3 3) a)
    else
      stepLoop layout s maxLevel maxCount (i + 1) (pcShift + 2) (lvlShift + b) critCount
        (visit (setField (setField s lvlShift valMask (l + 1)) pcShift 3 1) a)
  else
    stepLoop layout s maxLevel maxCount (i + 1) (pcShift + 2) (lvlShift + b) (critCount + 1)
      (visit (setField (setField s lvlShift valMask 0) pcShift 3 0) a)

/--
Breadth-first explicit-state exploration of Peterson's filter lock using the
bit-packed state representation and `FlatStateSet`. Variant 1: the two inner
passes are tail-recursive functions over `UInt64` arguments instead of
`for` loops with mutable variables.
-/
def checkBFS (layout : PackedLayout) : CheckResult := Id.run do
  let n := layout.n
  let initialCap := if n >= 6 then 1 <<< 22 else if n == 5 then 1 <<< 18 else 1 <<< 14
  let (visited, _) := (FlatStateSet.empty initialCap).insertNew 0
  let mut a : Acc := ⟨visited, Array.mkEmpty 1024, 0⟩
  let mut frontier : Array Nat := #[0]
  let mut violations : Nat := 0
  while !frontier.isEmpty do
    a := { a with next := Array.mkEmpty 1024 }
    for rawState in frontier do
      let s : UInt64 := rawState.toUInt64
      let (maxLevel, maxCount) := maxLevelLoop layout.bitsPerVal layout.valMask n.toUInt64 s 0 layout.levelBase 0 0
      let (a', critCount) := stepLoop layout s maxLevel maxCount 0 0 layout.levelBase 0 a
      a := a'
      if critCount >= 2 then
        violations := violations + 1
    frontier := a.next
  return {
    n := n
    states := a.visited.count
    transitions := a.transitions
    violations := violations
  }

end PackedLayout

end Peterson
