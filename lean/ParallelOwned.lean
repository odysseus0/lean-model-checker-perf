import Counters
import Std.Sync.Channel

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

@[inline] def insert (table : Tbl) (s : PackedState) : Tbl × Bool :=
  probe table (s.bits + 1) ((mix s.bits).toUSize &&& table.mask)

partial def conflict (n : UInt64) (s : PackedState) (i l k : UInt64) : Bool :=
  if k == n then false
  else if k != i && s.level k >= l then true
  else conflict n s i l (k + 1)

partial def critCount (n : UInt64) (s : PackedState) (i acc : UInt64) : UInt64 :=
  if i == n then acc else critCount n s (i + 1) (if s.pc i == 3 then acc + 1 else acc)



@[inline] def shardOf (k : Nat) (s : PackedState) : Nat := ((mix s.bits) >>> 40).toNat % k

structure Report where
  bufs : Array (Array Nat)
  transitions : Nat
  viol : Nat
  fresh : Nat
  deriving Inhabited

structure Work where
  table : Tbl
  bufs : Array (Array Nat)
  transitions : Nat
  viol : Nat

@[inline] def route (k : Nat) (t : PackedState) (w : Work) : Work :=
  let ⟨table, bufs, tr, v⟩ := w
  ⟨table, bufs.modify (shardOf k t) (·.push t.bits.toNat), tr + 1, v⟩

partial def expand (k : Nat) (n : UInt64) (s : PackedState) (i : UInt64) (w : Work) : Work :=
  if i == n then w else
  let pc := s.pc i
  let w :=
    if pc == 0 then route k ((s.setLevel i 1).setPc i 1) w
    else if pc == 1 then
      let l := s.level i
      route k ((s.setVictim n l i).setPc i 2) w
    else if pc == 2 then
      let l := s.level i
      if conflict n s i l 0 && s.victim n l == i then w
      else if l == n - 1 then route k (s.setPc i 3) w
      else route k ((s.setLevel i (l + 1)).setPc i 1) w
    else route k ((s.setLevel i 0).setPc i 0) w
  expand k n s (i + 1) w

partial def absorb (k : Nat) (n : UInt64) (buf : Array Nat) (i : Nat) (w : Work) (fresh : Nat) : Work × Nat :=
  if h : i < buf.size then
    let s : PackedState := ⟨buf[i].toUInt64⟩
    let ⟨table, bufs, tr, v⟩ := w
    let (table, isNew) := insert table s
    let w : Work := ⟨table, bufs, tr, v⟩
    if isNew then
      let w := if critCount n s 0 0 > 1 then { w with viol := w.viol + 1 } else w
      absorb k n buf (i + 1) (expand k n s 0 w) (fresh + 1)
    else absorb k n buf (i + 1) w fresh
  else (w, fresh)

partial def workerLoop (k : Nat) (n : UInt64) (inbox : Std.Channel.Sync (Option (Array (Array Nat))))
    (outbox : Std.Channel.Sync Report) (table : Tbl) : BaseIO Unit := do
  match ← inbox.recv with
  | none => pure ()
  | some incoming =>
    let mut w : Work := ⟨table, Array.replicate k #[], 0, 0⟩
    let mut fresh := 0
    for buf in incoming do
      let (w', f) := absorb k n buf 0 w fresh
      w := w'
      fresh := f
    let ⟨table, bufs, tr, v⟩ := w
    outbox.send ⟨bufs, tr, v, fresh⟩
    workerLoop k n inbox outbox table

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "22").toNat!
  let k := (args.getD 2 "1").toNat!
  let t0 ← Counters.start
  let shardBits := Nat.log2 ((1 <<< capBits) / k)
  let inboxes ← (Array.range k).mapM fun _ => (Std.Channel.Sync.new : BaseIO (Std.Channel.Sync (Option (Array (Array Nat)))))
  let outboxes ← (Array.range k).mapM fun _ => (Std.Channel.Sync.new : BaseIO (Std.Channel.Sync Report))
  let mut workers := #[]
  for ((inbox, outbox), _) in (inboxes.zip outboxes).zipIdx do
    let t ← IO.asTask (prio := .dedicated) do
      let cap := 1 <<< shardBits
      let bytes := zeros (cap * 8)
      let m : USize := (cap - 1).toUSize
      if h : bytes.size = (m.toNat + 1) * 8 ∧ (m.toNat + 1) * 8 ≤ 2 ^ 32 then
        workerLoop k n inbox outbox ⟨bytes, m, h.1, h.2⟩
      else pure ()
    workers := workers.push t
  let init : PackedState := ⟨0⟩
  let j0 := shardOf k init
  for (inbox, j) in inboxes.zipIdx do
    inbox.send (some (if j == j0 then #[#[init.bits.toNat]] else #[]))
  let mut count := 0
  let mut transitions := 0
  let mut viol := 0
  repeat
    let mut reports : Array Report := #[]
    for outbox in outboxes do
      reports := reports.push (← outbox.recv)
    for r in reports do
      count := count + r.fresh
      transitions := transitions + r.transitions
      viol := viol + r.viol
    let pending := reports.foldl (fun acc r => acc + r.bufs.foldl (· + ·.size) 0) 0
    if pending == 0 then break
    for (inbox, j) in inboxes.zipIdx do
      inbox.send (some (reports.map (·.bufs[j]!)))
  for inbox in inboxes do
    inbox.send none
  for t in workers do
    let _ ← IO.wait t
  let t1 ← Counters.stop
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={count} transitions={transitions} violations={viol} k={k} mode=owned time={dt}s ns_per_state={dt * 1e9 / count.toFloat}"
