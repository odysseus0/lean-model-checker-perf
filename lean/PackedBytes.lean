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

@[inline] def rd (b : ByteArray) (i : Nat) : UInt64 :=
  let o := i * 8
  b[o]!.toUInt64 ||| (b[o+1]!.toUInt64 <<< 8) ||| (b[o+2]!.toUInt64 <<< 16) ||| (b[o+3]!.toUInt64 <<< 24) |||
  (b[o+4]!.toUInt64 <<< 32) ||| (b[o+5]!.toUInt64 <<< 40) ||| (b[o+6]!.toUInt64 <<< 48) ||| (b[o+7]!.toUInt64 <<< 56)

@[inline] def wr (b : ByteArray) (i : Nat) (v : UInt64) : ByteArray :=
  let o := i * 8
  let b := b.set! o v.toUInt8
  let b := b.set! (o+1) (v >>> 8).toUInt8
  let b := b.set! (o+2) (v >>> 16).toUInt8
  let b := b.set! (o+3) (v >>> 24).toUInt8
  let b := b.set! (o+4) (v >>> 32).toUInt8
  let b := b.set! (o+5) (v >>> 40).toUInt8
  let b := b.set! (o+6) (v >>> 48).toUInt8
  b.set! (o+7) (v >>> 56).toUInt8

def zeros (n : Nat) : ByteArray :=
  if n ≤ 1 then (if n = 0 then ByteArray.empty else ByteArray.empty.push 0)
  else
    let a := zeros (n / 2)
    let b := a ++ a
    if n % 2 = 1 then b.push 0 else b
termination_by n
decreasing_by omega

partial def probe (table : ByteArray) (mask : UInt64) (key : UInt64) (i : UInt64) : ByteArray × Bool :=
  let v := rd table i.toNat
  if v == 0 then (wr table i.toNat key, true)
  else if v == key then (table, false)
  else probe table mask key ((i + 1) &&& mask)

@[inline] def insert (table : ByteArray) (mask s : UInt64) : ByteArray × Bool :=
  probe table mask (s + 1) (mix s &&& mask)

partial def conflict (n s i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && levelOf s k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n s i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if pcOf s i == 3 then acc + 1 else acc)

structure Search where
  table : ByteArray
  next : Array UInt64
  count : Nat
  transitions : Nat

@[inline] def visit (mask t : UInt64) (a : Search) : Search :=
  let (table, fresh) := insert a.table mask t
  if fresh then { table, next := a.next.push t, count := a.count + 1, transitions := a.transitions + 1 }
  else { a with table, transitions := a.transitions + 1 }

partial def expand (n mask s i : UInt64) (a : Search) : Search :=
  if i == n then a else
  let pc := pcOf s i
  let a :=
    if pc == 0 then visit mask (setPc (setLevel s i 1) i 1) a
    else if pc == 1 then
      let l := levelOf s i
      visit mask (setPc (setVictim n s l i) i 2) a
    else if pc == 2 then
      let l := levelOf s i
      if conflict n s i l 0 && victimOf n s l == i then a
      else if l == n - 1 then visit mask (setPc s i 3) a
      else visit mask (setPc (setLevel s i (l + 1)) i 1) a
    else visit mask (setPc (setLevel s i 0) i 0) a
  expand n mask s (i + 1) a

partial def level (n mask : UInt64) (frontier : Array UInt64) (j : Nat) (a : Search) (viol : Nat) : Search × Nat :=
  if h : j < frontier.size then
    let s := frontier[j]
    let viol := if critCount n s 0 0 > 1 then viol + 1 else viol
    level n mask frontier (j + 1) (expand n mask s 0 a) viol
  else (a, viol)

partial def bfs (n mask : UInt64) (frontier : Array UInt64) (a : Search) (viol : Nat) : Search × Nat :=
  if frontier.isEmpty then (a, viol) else
  let (a, viol) := level n mask frontier 0 { a with next := #[] } viol
  bfs n mask a.next a viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let cap := 1 <<< capBits
  let mask : UInt64 := (cap - 1).toUInt64
  let t0 ← IO.monoNanosNow
  let table := zeros (cap * 8)
  let (table, _) := insert table mask 0
  let (a, viol) := bfs n mask #[0] { table, next := #[], count := 1, transitions := 0 } 0
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={a.count} transitions={a.transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / a.count.toFloat}"
