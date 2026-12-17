@[inline] def pcOf (s : UInt64) (i : UInt64) : UInt64 := (s >>> (5 * i)) &&& 3
@[inline] def levelOf (s : UInt64) (i : UInt64) : UInt64 := (s >>> (5 * i + 2)) &&& 7
@[inline] def victimOf (n s l : UInt64) : UInt64 := (s >>> (5 * n + 3 * (l - 1))) &&& 7
@[inline] def setPc (s i v : UInt64) : UInt64 := (s &&& ~~~(3 <<< (5 * i))) ||| (v <<< (5 * i))
@[inline] def setLevel (s i v : UInt64) : UInt64 := (s &&& ~~~(7 <<< (5 * i + 2))) ||| (v <<< (5 * i + 2))
@[inline] def setVictim (n s l v : UInt64) : UInt64 :=
  let sh := 5 * n + 3 * (l - 1)
  (s &&& ~~~(7 <<< sh)) ||| (v <<< sh)

@[inline] def mix (x : UInt64) : UInt64 :=
  let h := x * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

@[specialize] partial def probe (table : Array UInt64) (mask : UInt64) (key : UInt64) (i : UInt64) : Array UInt64 × Bool :=
  let v := table[i.toNat]!
  if v == 0 then (table.set! i.toNat key, true)
  else if v == key then (table, false)
  else probe table mask key ((i + 1) &&& mask)

@[inline] def insert (table : Array UInt64) (mask s : UInt64) : Array UInt64 × Bool :=
  probe table mask (s + 1) (mix s &&& mask)

partial def conflict (n s i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && levelOf s k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n s i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if pcOf s i == 3 then acc + 1 else acc)

structure Search where
  table : Array UInt64
  next : Array UInt64
  count : Nat
  transitions : Nat

@[inline] def visit (mask t : UInt64) (a : Search) : Search :=
  let (table, fresh) := insert a.table mask t
  if fresh then { table, next := a.next.push t, count := a.count + 1, transitions := a.transitions + 1 }
  else { a with table, transitions := a.transitions + 1 }


@[specialize] partial def expandF {β : Type} (n s i : UInt64) (a : β) (f : β → UInt64 → β) : β :=
  if i == n then a else
  let pc := pcOf s i
  let a :=
    if pc == 0 then f a (setPc (setLevel s i 1) i 1)
    else if pc == 1 then
      let l := levelOf s i
      f a (setPc (setVictim n s l i) i 2)
    else if pc == 2 then
      let l := levelOf s i
      if conflict n s i l 0 && victimOf n s l == i then a
      else if l == n - 1 then f a (setPc s i 3)
      else f a (setPc (setLevel s i (l + 1)) i 1)
    else f a (setPc (setLevel s i 0) i 0)
  expandF n s (i + 1) a f

class Model (M : Type) where
  foldSucc {β : Type} : M → UInt64 → β → (β → UInt64 → β) → β
  bad : M → UInt64 → Bool

structure FL where
  n : UInt64

instance : Model FL where
  foldSucc m s a f := expandF m.n s 0 a f
  bad m s := critCount m.n s 0 0 > 1

@[specialize] partial def level {M : Type} [Model M] (m : M) (mask : UInt64) (frontier : Array UInt64) (j : Nat) (a : Search) (viol : Nat) : Search × Nat :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if Model.bad m s then viol + 1 else viol
    let a := Model.foldSucc m s a (fun a t => visit mask t a)
    level m mask frontier (j + 1) a viol
  else (a, viol)

@[specialize] partial def bfs {M : Type} [Model M] (m : M) (mask : UInt64) (frontier : Array UInt64) (a : Search) (viol : Nat) : Search × Nat :=
  if frontier.isEmpty then (a, viol) else
  let (a, viol) := level m mask frontier 0 { a with next := #[] } viol
  bfs m mask a.next a viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let cap := 1 <<< capBits
  let mask : UInt64 := (cap - 1).toUInt64
  let t0 ← IO.monoNanosNow
  let table := Array.replicate cap (0 : UInt64)
  let (table, _) := insert table mask 0
  let (a, viol) := bfs ({ n } : FL) mask #[0] { table, next := #[], count := 1, transitions := 0 } 0
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={a.count} transitions={a.transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / a.count.toFloat}"
