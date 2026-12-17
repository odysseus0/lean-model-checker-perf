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

structure St where
  bits : UInt64
  depth : UInt64

structure Search where
  table : Tbl
  next : Array St
  count : Nat
  transitions : Nat

@[inline] def visit (st : St) (a : Search) : Search :=
  let (table, fresh) := insert a.table st.bits
  if fresh then { table, next := a.next.push st, count := a.count + 1, transitions := a.transitions + 1 }
  else { a with table, transitions := a.transitions + 1 }

partial def expand (n : UInt64) (st : St) (i : UInt64) (a : Search) : Search :=
  if i == n then a else
  let s := st.bits
  let d := st.depth + 1
  let pc := pcOf s i
  let a :=
    if pc == 0 then visit ⟨setPc (setLevel s i 1) i 1, d⟩ a
    else if pc == 1 then
      let l := levelOf s i
      visit ⟨setPc (setVictim n s l i) i 2, d⟩ a
    else if pc == 2 then
      let l := levelOf s i
      if conflict n s i l 0 && victimOf n s l == i then a
      else if l == n - 1 then visit ⟨setPc s i 3, d⟩ a
      else visit ⟨setPc (setLevel s i (l + 1)) i 1, d⟩ a
    else visit ⟨setPc (setLevel s i 0) i 0, d⟩ a
  expand n st (i + 1) a

partial def level (n : UInt64) (frontier : Array St) (j : Nat) (a : Search) (viol : Nat) : Search × Nat :=
  if h : j < frontier.size then
    let st := frontier[j]
    let viol := if critCount n st.bits 0 0 > 1 then viol + 1 else viol
    level n frontier (j + 1) (expand n st 0 a) viol
  else (a, viol)

partial def bfs (n : UInt64) (frontier : Array St) (a : Search) (viol : Nat) : Search × Nat :=
  if frontier.isEmpty then (a, viol) else
  let (a, viol) := level n frontier 0 { a with next := #[] } viol
  bfs n a.next a viol

def main (args : List String) : IO Unit := do
  let n := (args.headD "5").toNat!.toUInt64
  let capBits := (args.getD 1 "26").toNat!
  let cap := 1 <<< capBits
  let t0 ← IO.monoNanosNow
  let bytes := zeros (cap * 8)
  let m : USize := (cap - 1).toUSize
  if h : bytes.size = (m.toNat + 1) * 8 ∧ (m.toNat + 1) * 8 ≤ 2 ^ 32 then
  let table : Tbl := ⟨bytes, m, h.1, h.2⟩
  let (table, _) := insert table 0
  let (a, viol) := bfs n #[⟨0, 0⟩] { table, next := #[], count := 1, transitions := 0 } 0
  let t1 ← IO.monoNanosNow
  let dt := (t1 - t0).toFloat / 1e9
  IO.println s!"n={n} states={a.count} transitions={a.transitions} violations={viol} time={dt}s ns_per_state={dt * 1e9 / a.count.toFloat}"
  else IO.println "bad capacity"
