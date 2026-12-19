import Counters
structure PackedState where
  bits : UInt64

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

@[specialize] partial def probe (table : Array UInt64) (mask : UInt64) (key : UInt64) (i : UInt64) : Array UInt64 × Bool :=
  let v := table[i.toNat]!
  if v == 0 then (table.set! i.toNat key, true)
  else if v == key then (table, false)
  else probe table mask key ((i + 1) &&& mask)

@[inline] def insert (table : Array UInt64) (mask : UInt64) (s : PackedState) : Array UInt64 × Bool :=
  probe table mask (s.bits + 1) (mix s.bits &&& mask)

partial def conflict (n : UInt64) (s : PackedState) (i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && s.level k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n : UInt64) (s : PackedState) (i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if s.pc i == 3 then acc + 1 else acc)

structure Search where
  table : Array UInt64
  next : Array PackedState
  count : Nat
  transitions : Nat

@[inline] def visit (mask : UInt64) (t : PackedState) (a : Search) : Search :=
  let (table, fresh) := insert a.table mask t
  if fresh then { table, next := a.next.push t, count := a.count + 1, transitions := a.transitions + 1 }
  else { a with table, transitions := a.transitions + 1 }


structure FLSuccs where
  n : UInt64
  s : PackedState

@[specialize] partial def FLSuccs.loop {m : Type → Type} [Monad m] {β : Type} (n : UInt64) (s : PackedState) (i : UInt64) (b : β)
    (f : PackedState → β → m (ForInStep β)) : m β := do
  if i == n then return b
  let pc := s.pc i
  let t? : Option PackedState :=
    if pc == 0 then some ((s.setLevel i 1).setPc i 1)
    else if pc == 1 then
      let l := s.level i
      some ((s.setVictim n l i).setPc i 2)
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l 0 && s.victim n l == i then none
      else if l == n - 1 then some (s.setPc i 3)
      else some ((s.setLevel i (l + 1)).setPc i 1)
    else some ((s.setLevel i 0).setPc i 0)
  match t? with
  | none => FLSuccs.loop n s (i + 1) b f
  | some t =>
    match ← f t b with
    | .done b => return b
    | .yield b => FLSuccs.loop n s (i + 1) b f

instance {m : Type → Type} [Monad m] : ForIn m FLSuccs PackedState where
  forIn x b f := FLSuccs.loop x.n x.s 0 b f

class Model (M : Type) (S : outParam Type) where
  succs : M → PackedState → S
  bad : M → PackedState → Bool

structure FL where
  n : UInt64

instance : Model FL FLSuccs where
  succs m s := ⟨m.n, s⟩
  bad m s := critCount m.n s 0 0 > 1

@[specialize] partial def level {M S : Type} [Model M S] [ForIn Id S PackedState] (m : M) (mask : UInt64) (frontier : Array PackedState) (j : Nat) (a : Search) (viol : Nat) : Search × Nat :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if Model.bad m s then viol + 1 else viol
    let a := Id.run do
      let mut a := a
      for t in Model.succs m s do
        a := visit mask t a
      return a
    level m mask frontier (j + 1) a viol
  else (a, viol)

@[specialize] partial def bfs {M S : Type} [Model M S] [ForIn Id S PackedState] (m : M) (mask : UInt64) (frontier : Array PackedState) (a : Search) (viol : Nat) : Search × Nat :=
  if frontier.isEmpty then (a, viol) else
  let (a, viol) := level m mask frontier 0 { a with next := #[] } viol
  bfs m mask a.next a viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let cap := 1 <<< capBits
  let mask : UInt64 := (cap - 1).toUInt64
  let t0 ← Counters.start
  let table := Array.replicate cap (0 : UInt64)
  let init : PackedState := ⟨0⟩
  let (table, _) := insert table mask init
  let (a, viol) := bfs ({ n } : FL) mask #[init] { table, next := #[], count := 1, transitions := 0 } 0
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={a.count} transitions={a.transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / a.count.toFloat}"
