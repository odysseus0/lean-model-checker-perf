import Counters
@[inline] def mix (x : UInt64) : UInt64 :=
  let h := x * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

@[inline] def probe (t : ByteArray) (key : UInt64) : UInt64 :=
  let i := ((mix key).toUSize &&& ((t.usize >>> 3) - 1)) <<< 3
  if h : i.toNat + 8 ≤ t.size then t.ugetUInt64LE i h else 0

@[noinline, export shared_read_step_owned] def stepOwned (t : ByteArray) (acc i : UInt64) : UInt64 :=
  acc ^^^ probe t (i + acc)

partial def loopOwned (t : ByteArray) (acc i n : UInt64) : UInt64 :=
  if i == n then acc else loopOwned t (stepOwned t acc i) (i + 1) n

@[noinline] def stepBorrow (t : @& ByteArray) (acc i : UInt64) : UInt64 :=
  acc ^^^ probe t (i + acc)

partial def loopBorrow (t : @& ByteArray) (acc i n : UInt64) : UInt64 :=
  if i == n then acc else loopBorrow t (stepBorrow t acc i) (i + 1) n

def build (words : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (words * 8)
  for j in [0:words] do
    let v := mix j.toUInt64
    for s in [0:8] do
      b := b.push (v >>> (8 * s).toUInt64).toUInt8
  return b

def main (args : List String) : IO Unit := do
  let k := (args.headD "1").toNat!
  let mode := args.getD 1 "owned"
  let iters := (args.getD 2 "20000000").toNat!.toUInt64
  let t := build (1 <<< (args.getD 3 "12").toNat!)
  let t ← if mode == "persistent" then unsafe Runtime.markPersistent t else pure t
  let t0 ← Counters.start
  let tasks := (List.range k).map fun j =>
    Task.spawn (prio := .dedicated) fun _ =>
      if mode == "borrowed" then loopBorrow t j.toUInt64 0 iters
      else loopOwned t j.toUInt64 0 iters
  let rs := tasks.map Task.get
  let t1 ← Counters.stop
  let x := rs.foldl (· ^^^ ·) 0
  IO.println s!"k={k} mode={mode} result={x} ns_per_iter={(t1 - t0).toFloat / iters.toFloat}"
