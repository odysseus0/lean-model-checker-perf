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

def successors (n : UInt64) (s : PackedState) : Array PackedState := Id.run do
  let mut out := #[]
  for i in [0:n.toNat] do
    let i := i.toUInt64
    let pc := s.pc i
    if pc == 0 then out := out.push ((s.setLevel i 1).setPc i 1)
    else if pc == 1 then
      let l := s.level i
      out := out.push ((s.setVictim n l i).setPc i 2)
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l 0 && s.victim n l == i then pure ()
      else if l == n - 1 then out := out.push (s.setPc i 3)
      else out := out.push ((s.setLevel i (l + 1)).setPc i 1)
    else out := out.push ((s.setLevel i 0).setPc i 0)
  return out

@[specialize] partial def level (step : PackedState → Array PackedState) (bad : PackedState → Bool) (mask : UInt64) (frontier : Array PackedState) (j : Nat) (a : Search) (viol : Nat) : Search × Nat :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if bad s then viol + 1 else viol
    let a := (step s).foldl (fun a t => visit mask t a) a
    level step bad mask frontier (j + 1) a viol
  else (a, viol)

@[specialize] partial def bfs (step : PackedState → Array PackedState) (bad : PackedState → Bool) (mask : UInt64) (frontier : Array PackedState) (a : Search) (viol : Nat) : Search × Nat :=
  if frontier.isEmpty then (a, viol) else
  let (a, viol) := level step bad mask frontier 0 { a with next := #[] } viol
  bfs step bad mask a.next a viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let cap := 1 <<< capBits
  let mask : UInt64 := (cap - 1).toUInt64
  let t0 ← Counters.start
  let table := Array.replicate cap (0 : UInt64)
  let s0 : PackedState := ⟨0⟩
  let (table, _) := insert table mask s0
  let init : Search := { table, next := #[], count := 1, transitions := 0 }
  let (a, viol) := if n == 6 then bfs (successors 6) (fun s => critCount 6 s 0 0 > 1) mask #[s0] init 0 else bfs (successors 7) (fun s => critCount 7 s 0 0 > 1) mask #[s0] init 0
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={a.count} transitions={a.transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / a.count.toFloat}"
