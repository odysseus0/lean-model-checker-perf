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

structure Tbl where
  bytes : ByteArray
  mask : USize
  hsz : bytes.size = (mask.toNat + 1) * 8
  hcap : (mask.toNat + 1) * 8 ≤ 2 ^ 32

theorem and_le (x m : USize) : (x &&& m).toNat ≤ m.toNat := by
  rw [USize.toNat_and]; exact Nat.and_le_right

theorem off (t : Tbl) (x : USize) : ((x &&& t.mask) <<< 3).toNat + 8 ≤ t.bytes.size := by
  have h1 := and_le x t.mask
  have h2 := t.hcap
  have h3 := t.hsz
  have hs : 2 ^ 32 ≤ USize.size := USize.le_size
  rw [Lean.Runtime.Big.BigNat.shiftLeft_toNat _ (by omega)]
  omega

@[inline] def rd (t : Tbl) (i : USize) : UInt64 :=
  t.bytes.ugetUInt64LE ((i &&& t.mask) <<< 3) (off t i)

@[inline] def wr (t : Tbl) (i : USize) (v : UInt64) : Tbl :=
  let ⟨b, m, hsz, hcap⟩ := t
  ⟨b.usetUInt64LE ((i &&& m) <<< 3) v (off ⟨b, m, hsz, hcap⟩ i),
   m, by rw [Lean.Runtime.Big.BigNat.size_usetUInt64LE]; exact hsz, hcap⟩

def zeros (n : Nat) : ByteArray :=
  if n ≤ 1 then (if n = 0 then ByteArray.empty else ByteArray.empty.push 0)
  else
    let a := zeros (n / 2)
    let b := a ++ a
    if n % 2 = 1 then b.push 0 else b
termination_by n
decreasing_by omega

partial def probe (table : Tbl) (key : UInt64) (i : USize) : Tbl × Bool :=
  let v := rd table i
  if v == 0 then (wr table i key, true)
  else if v == key then (table, false)
  else probe table key ((i + 1) &&& table.mask)

@[inline] def insert (table : Tbl) (s : UInt64) : Tbl × Bool :=
  probe table (s + 1) ((mix s).toUSize &&& table.mask)

partial def conflict (n s i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && levelOf s k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n s i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if pcOf s i == 3 then acc + 1 else acc)


@[inline] def shardOf (k : Nat) (s : UInt64) : Nat := ((mix s) >>> 40).toNat % k

structure Out where
  bufs : Array (Array UInt64)
  transitions : Nat
  viol : Nat

@[inline] def route (k : Nat) (t : UInt64) (o : Out) : Out :=
  let ⟨bufs, tr, v⟩ := o
  let j := shardOf k t
  ⟨bufs.modify j (·.push t), tr + 1, v⟩

partial def expand (k : Nat) (n s i : UInt64) (o : Out) : Out :=
  if i == n then o else
  let pc := pcOf s i
  let o :=
    if pc == 0 then route k (setPc (setLevel s i 1) i 1) o
    else if pc == 1 then
      let l := levelOf s i
      route k (setPc (setVictim n s l i) i 2) o
    else if pc == 2 then
      let l := levelOf s i
      if conflict n s i l 0 && victimOf n s l == i then o
      else if l == n - 1 then route k (setPc s i 3) o
      else route k (setPc (setLevel s i (l + 1)) i 1) o
    else route k (setPc (setLevel s i 0) i 0) o
  expand k n s (i + 1) o

partial def expandSlice (k : Nat) (n : UInt64) (frontier : Array UInt64) (j hi : Nat) (o : Out) : Out :=
  if h : j < hi ∧ j < frontier.size then
    let s := frontier[j]
    let o := if critCount n s 0 0 > 1 then { o with viol := o.viol + 1 } else o
    expandSlice k n frontier (j + 1) hi (expand k n s 0 o)
  else o

def phase1 (k : Nat) (n : UInt64) (frontier : Array UInt64) (lo hi : Nat) : Out :=
  expandSlice k n frontier lo hi ⟨Array.replicate k #[], 0, 0⟩

partial def insertAll (cands : Array UInt64) (i : Nat) (table : Tbl) (next : Array UInt64) : Tbl × Array UInt64 :=
  if h : i < cands.size then
    let t := cands[i]
    let (table, fresh) := insert table t
    insertAll cands (i + 1) table (if fresh then next.push t else next)
  else (table, next)

def phase2 (j : Nat) (outs : Array Out) (table : Tbl) : Tbl × Array UInt64 := Id.run do
  let mut table := table
  let mut next : Array UInt64 := #[]
  for o in outs do
    let (t', nx) := insertAll (o.bufs[j]!) 0 table next
    table := t'
    next := nx
  return (table, next)

def runJobs {α : Type} (useTasks : Bool) (jobs : Array (Unit → α)) : Array α :=
  if useTasks then
    let ts := jobs.map fun f => Task.spawn f
    ts.map Task.get
  else jobs.map fun f => f ()

partial def bfs (useTasks : Bool) (k : Nat) (n : UInt64) (frontier : Array UInt64)
    (tables : Array Tbl) (count transitions viol : Nat) : Nat × Nat × Nat :=
  if frontier.isEmpty then (count, transitions, viol) else
  let sz := frontier.size
  let slice := (sz + k - 1) / k
  let outs := runJobs useTasks <| (Array.range k).map fun i =>
    fun _ => phase1 k n frontier (i * slice) (min sz ((i + 1) * slice))
  let transitions := outs.foldl (· + ·.transitions) transitions
  let viol := outs.foldl (· + ·.viol) viol
  let res := runJobs useTasks <| (Array.range k).zipWith (fun j tbl => fun _ => phase2 j outs tbl) tables
  let tables := res.map (·.1)
  let next := res.foldl (fun acc r => acc ++ r.2) #[]
  bfs useTasks k n next tables (count + next.size) transitions viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "22").toNat!
  let k := (args.getD 2 "1").toNat!
  let useTasks := args.getD 3 "task" == "task"
  let t0 ← IO.monoNanosNow
  let shardCap := (1 <<< capBits) / k
  let shardBits := Nat.log2 shardCap
  let cap := 1 <<< shardBits
  let bytes := zeros (cap * 8)
  let m : USize := (cap - 1).toUSize
  if h : bytes.size = (m.toNat + 1) * 8 ∧ (m.toNat + 1) * 8 ≤ 2 ^ 32 then
    let empty : Tbl := ⟨bytes, m, h.1, h.2⟩
    let tables := (Array.range k).map fun j =>
      if j == shardOf k 0 then (insert empty 0).1 else empty
    let (count, transitions, viol) := bfs useTasks k n #[0] tables 1 0 0
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0).toFloat / 1e9
    IO.println s!"n={n} states={count} transitions={transitions} violations={viol} k={k} mode={if useTasks then "task" else "seq"} time={dt}s ns_per_state={dt * 1e9 / count.toFloat}"
  else IO.println "bad capacity"
