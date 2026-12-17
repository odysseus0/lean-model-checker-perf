structure St where
  bits : UInt64

@[noinline] def St.setPc (s : St) (i v : UInt64) : St :=
  ⟨(s.bits &&& ~~~(3 <<< (5 * i))) ||| (v <<< (5 * i))⟩

structure St2 where
  bits : UInt64
  victims : UInt64

@[noinline] def St2.setPc (s : St2) (i v : UInt64) : St2 :=
  { s with bits := (s.bits &&& ~~~(3 <<< (5 * i))) ||| (v <<< (5 * i)) }

@[noinline] def readChecked (b : ByteArray) (o : USize) : UInt64 :=
  if h : o.toNat + 8 ≤ b.size then b.ugetUInt64LE o h else 0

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

@[noinline] def rd (t : Tbl) (i : USize) : UInt64 :=
  t.bytes.ugetUInt64LE ((i &&& t.mask) <<< 3) (off t i)
