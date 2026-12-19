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

@[inline] def rd (b : FloatArray) (i : Nat) : UInt64 := (b.get! i).toBits

@[inline] def wr (b : FloatArray) (i : Nat) (v : UInt64) : FloatArray := b.set! i (Float.ofBits v)

def zeros (b : FloatArray) : Nat → FloatArray
  | 0 => b
  | k + 1 => zeros (b.push (Float.ofBits 0)) k

partial def probe (table : FloatArray) (mask : UInt64) (key : UInt64) (i : UInt64) : FloatArray × Bool :=
  let v := rd table i.toNat
  if v == 0 then (wr table i.toNat key, true)
  else if v == key then (table, false)
  else probe table mask key ((i + 1) &&& mask)

@[inline] def insert (table : FloatArray) (mask : UInt64) (s : PackedState) : FloatArray × Bool :=
  probe table mask (s.bits + 1) (mix s.bits &&& mask)

partial def conflict (n : UInt64) (s : PackedState) (i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && s.level k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n : UInt64) (s : PackedState) (i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if s.pc i == 3 then acc + 1 else acc)

structure Search where
  table : FloatArray
  next : Array PackedState
  count : Nat
  transitions : Nat

@[inline] def visit (mask : UInt64) (t : PackedState) (a : Search) : Search :=
  let (table, fresh) := insert a.table mask t
  if fresh then { table, next := a.next.push t, count := a.count + 1, transitions := a.transitions + 1 }
  else { a with table, transitions := a.transitions + 1 }

partial def expand (n mask : UInt64) (s : PackedState) (i : UInt64) (a : Search) : Search :=
  if i == n then a else
  let pc := s.pc i
  let a :=
    if pc == 0 then visit mask ((s.setLevel i 1).setPc i 1) a
    else if pc == 1 then
      let l := s.level i
      visit mask ((s.setVictim n l i).setPc i 2) a
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l 0 && s.victim n l == i then a
      else if l == n - 1 then visit mask (s.setPc i 3) a
      else visit mask ((s.setLevel i (l + 1)).setPc i 1) a
    else visit mask ((s.setLevel i 0).setPc i 0) a
  expand n mask s (i + 1) a

partial def level (n mask : UInt64) (frontier : Array PackedState) (j : Nat) (a : Search) (viol : Nat) : Search × Nat :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if critCount n s 0 0 > 1 then viol + 1 else viol
    level n mask frontier (j + 1) (expand n mask s 0 a) viol
  else (a, viol)

partial def bfs (n mask : UInt64) (frontier : Array PackedState) (a : Search) (viol : Nat) : Search × Nat :=
  if frontier.isEmpty then (a, viol) else
  let (a, viol) := level n mask frontier 0 { a with next := #[] } viol
  bfs n mask a.next a viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let cap := 1 <<< capBits
  let mask : UInt64 := (cap - 1).toUInt64
  let t0 ← Counters.start
  let table := zeros (FloatArray.emptyWithCapacity cap) cap
  let init : PackedState := ⟨0⟩
  let (table, _) := insert table mask init
  let (a, viol) := bfs n mask #[init] { table, next := #[], count := 1, transitions := 0 } 0
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={a.count} transitions={a.transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / a.count.toFloat}"
