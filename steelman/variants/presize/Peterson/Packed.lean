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

@[inline] private def setField (s shift mask val : UInt64) : UInt64 :=
  (s &&& ~~~(mask <<< shift)) ||| (val <<< shift)

@[inline] private def getVictim (layout : PackedLayout) (s l : UInt64) : UInt64 :=
  let shift := layout.victimBase + l * layout.bitsPerVal
  (s >>> shift) &&& layout.valMask

@[inline] private def setVictim (layout : PackedLayout) (s l v : UInt64) : UInt64 :=
  let shift := layout.victimBase + l * layout.bitsPerVal
  setField s shift layout.valMask v

/--
Breadth-first explicit-state exploration of Peterson's filter lock using the
bit-packed state representation and `FlatStateSet`.
-/
def checkBFS (layout : PackedLayout) : CheckResult := Id.run do
  let n := layout.n
  let b := layout.bitsPerVal
  let valMask := layout.valMask
  let levelBase := layout.levelBase
  let nMinus1 := layout.nMinus1

  let initialCap := if n >= 6 then 1 <<< 22 else if n == 5 then 1 <<< 18 else 1 <<< 14
  let mut visited := FlatStateSet.empty initialCap
  let (v0, _) := visited.insertNew 0
  visited := v0

  let mut frontier : Array Nat := #[0]
  let mut nextFrontier : Array Nat := Array.mkEmpty 1024
  let mut transitions : Nat := 0
  let mut violations : Nat := 0

  while !frontier.isEmpty do
    for rawState in frontier do
      let s : UInt64 := rawState.toUInt64

      -- Pass 1: find maximum level across all processes and how many processes attain it.
      -- For any process `i` with `l = level[i]`, there exists `k != i` with `level[k] >= l`
      -- iff either `l < maxLevel` or (`l == maxLevel` and `maxCount >= 2`).
      let mut maxLevel : UInt64 := 0
      let mut maxCount : UInt64 := 0
      let mut lvlShift : UInt64 := levelBase
      for _ in [:n] do
        let lvl := (s >>> lvlShift) &&& valMask
        if lvl > maxLevel then
          maxLevel := lvl
          maxCount := 1
        else if lvl == maxLevel then
          maxCount := maxCount + 1
        lvlShift := lvlShift + b

      -- Pass 2: check mutual exclusion and fire every enabled process transition.
      let mut critCount : UInt64 := 0
      let mut pcShift : UInt64 := 0
      let mut i64 : UInt64 := 0
      lvlShift := levelBase

      for _ in [:n] do
        let pc := (s >>> pcShift) &&& 3
        let mut stepped := false
        let mut s' : UInt64 := 0

        if pc == 0 then
          -- Idle -> Announce: level[i] := 1, pc[i] := 1
          s' := setField (setField s lvlShift valMask 1) pcShift 3 1
          stepped := true
        else if pc == 1 then
          -- Announce -> Wait: l = level[i], victim[l] := i, pc[i] := 2
          let l := (s >>> lvlShift) &&& valMask
          s' := setField (layout.setVictim s l i64) pcShift 3 2
          stepped := true
        else if pc == 2 then
          -- Wait: blocked iff victim[l] = i and some k != i has level[k] >= l
          let l := (s >>> lvlShift) &&& valMask
          let blocked :=
            layout.getVictim s l == i64 && (l < maxLevel || maxCount >= 2)
          if !blocked then
            if l == nMinus1 then
              s' := setField s pcShift 3 3
            else
              s' := setField (setField s lvlShift valMask (l + 1)) pcShift 3 1
            stepped := true
        else
          -- Critical -> Idle: pc[i] := 0, level[i] := 0
          critCount := critCount + 1
          s' := setField (setField s lvlShift valMask 0) pcShift 3 0
          stepped := true

        if stepped then
          transitions := transitions + 1
          let (v', isNew) := visited.insertNew s'
          visited := v'
          if isNew then
            nextFrontier := nextFrontier.push s'.toNat

        pcShift := pcShift + 2
        lvlShift := lvlShift + b
        i64 := i64 + 1

      if critCount >= 2 then
        violations := violations + 1

    let recycled := frontier.shrink 0
    frontier := nextFrontier
    nextFrontier := recycled

  return {
    n := n
    states := visited.count
    transitions := transitions
    violations := violations
  }

end PackedLayout

end Peterson
