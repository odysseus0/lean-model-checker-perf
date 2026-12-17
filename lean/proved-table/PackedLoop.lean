import Std
import WordStepLib

/-! # Packed BFS loop (prototype, UNPROVED, plain Lean; docs/packed-loop.md design)

Level-synchronous BFS over fixed-width records `K`. Expansion: one task per frontier chunk (a
pure function of its chunk), successors bucketed by record hash into shards. Merge: one task per
shard inserts its buckets into that shard's visited set; the new keys are the shard's slice of the
next frontier. Two visited sets: V1 `Std.HashMap ByteArray Unit`, V2 a flat open-addressing table
over one `ByteArray` with the records inline. Nothing here is proved or feeds a verdict. -/

namespace TF.PLoop

/-- What the loop needs of a record: its width in words, and word-wise hash, bytes and compare,
at an offset in a flat table. Instances: `UInt64`, `W2`..`W8` and `W8 × B`, which cover every
`TF.WStep.WordPack n`. -/
class PRec (K : Type) where
  nw : Nat
  hacc : K → UInt64 → UInt64
  haccAt : ByteArray → Nat → UInt64 → UInt64
  readAt : ByteArray → Nat → K
  pushTo : K → ByteArray → ByteArray
  writeAt : K → ByteArray → Nat → ByteArray
  eqAt : K → ByteArray → Nat → Bool

@[inline] def hstep (h w : UInt64) : UInt64 :=
  let h := (h ^^^ w) * 0x9E3779B97F4A7C15
  h ^^^ (h >>> 29)

@[inline] def hfin (h : UInt64) : UInt64 :=
  let h := (h ^^^ (h >>> 32)) * 0xBF58476D1CE4E5B9
  h ^^^ (h >>> 29)

@[inline] def rd (t : ByteArray) (o : Nat) : UInt64 :=
  (t.get! o).toUInt64 ||| ((t.get! (o + 1)).toUInt64 <<< 8) ||| ((t.get! (o + 2)).toUInt64 <<< 16) |||
  ((t.get! (o + 3)).toUInt64 <<< 24) ||| ((t.get! (o + 4)).toUInt64 <<< 32) |||
  ((t.get! (o + 5)).toUInt64 <<< 40) ||| ((t.get! (o + 6)).toUInt64 <<< 48) ||| ((t.get! (o + 7)).toUInt64 <<< 56)

@[inline] def wr (t : ByteArray) (o : Nat) (w : UInt64) : ByteArray :=
  (((((((t.set! o w.toUInt8).set! (o + 1) (w >>> 8).toUInt8).set! (o + 2) (w >>> 16).toUInt8).set! (o + 3)
    (w >>> 24).toUInt8).set! (o + 4) (w >>> 32).toUInt8).set! (o + 5) (w >>> 40).toUInt8).set! (o + 6)
    (w >>> 48).toUInt8).set! (o + 7) (w >>> 56).toUInt8

@[inline] def pushW (t : ByteArray) (w : UInt64) : ByteArray :=
  (((((((t.push w.toUInt8).push (w >>> 8).toUInt8).push (w >>> 16).toUInt8).push (w >>> 24).toUInt8).push
    (w >>> 32).toUInt8).push (w >>> 40).toUInt8).push (w >>> 48).toUInt8).push (w >>> 56).toUInt8

/-- `n` zero bytes, by doubling (no boxed temporary). -/
def zeros (n : Nat) : ByteArray :=
  if h : n ≤ 1 then (if n = 0 then ByteArray.empty else ByteArray.empty.push 0)
  else
    let a := zeros (n / 2)
    let b := a ++ a
    if n % 2 = 1 then b.push 0 else b
termination_by n
decreasing_by omega

instance : PRec UInt64 where
  nw := 1
  hacc k h := (hstep h k)
  haccAt t o h := (hstep h (rd t (o + 0)))
  readAt t o := rd t (o + 0)
  pushTo k t := (pushW t k)
  writeAt k t o := (wr t (o + 0) k)
  eqAt k t o := rd t (o + 0) == k

instance : PRec TF.WStep.W2 where
  nw := 2
  hacc k h := (hstep (hstep h k.w0) k.w1)
  haccAt t o h := (hstep (hstep h (rd t (o + 0))) (rd t (o + 8)))
  readAt t o := ⟨rd t (o + 0), rd t (o + 8)⟩
  pushTo k t := (pushW (pushW t k.w0) k.w1)
  writeAt k t o := (wr (wr t (o + 0) k.w0) (o + 8) k.w1)
  eqAt k t o := rd t (o + 0) == k.w0 && rd t (o + 8) == k.w1

instance : PRec TF.WStep.W3 where
  nw := 3
  hacc k h := (hstep (hstep (hstep h k.w0) k.w1) k.w2)
  haccAt t o h := (hstep (hstep (hstep h (rd t (o + 0))) (rd t (o + 8))) (rd t (o + 16)))
  readAt t o := ⟨rd t (o + 0), rd t (o + 8), rd t (o + 16)⟩
  pushTo k t := (pushW (pushW (pushW t k.w0) k.w1) k.w2)
  writeAt k t o := (wr (wr (wr t (o + 0) k.w0) (o + 8) k.w1) (o + 16) k.w2)
  eqAt k t o := rd t (o + 0) == k.w0 && rd t (o + 8) == k.w1 && rd t (o + 16) == k.w2

instance : PRec TF.WStep.W4 where
  nw := 4
  hacc k h := (hstep (hstep (hstep (hstep h k.w0) k.w1) k.w2) k.w3)
  haccAt t o h := (hstep (hstep (hstep (hstep h (rd t (o + 0))) (rd t (o + 8))) (rd t (o + 16))) (rd t (o + 24)))
  readAt t o := ⟨rd t (o + 0), rd t (o + 8), rd t (o + 16), rd t (o + 24)⟩
  pushTo k t := (pushW (pushW (pushW (pushW t k.w0) k.w1) k.w2) k.w3)
  writeAt k t o := (wr (wr (wr (wr t (o + 0) k.w0) (o + 8) k.w1) (o + 16) k.w2) (o + 24) k.w3)
  eqAt k t o := rd t (o + 0) == k.w0 && rd t (o + 8) == k.w1 && rd t (o + 16) == k.w2 && rd t (o + 24) == k.w3

instance : PRec TF.WStep.W5 where
  nw := 5
  hacc k h := (hstep (hstep (hstep (hstep (hstep h k.w0) k.w1) k.w2) k.w3) k.w4)
  haccAt t o h := (hstep (hstep (hstep (hstep (hstep h (rd t (o + 0))) (rd t (o + 8))) (rd t (o + 16))) (rd t (o + 24))) (rd t (o + 32)))
  readAt t o := ⟨rd t (o + 0), rd t (o + 8), rd t (o + 16), rd t (o + 24), rd t (o + 32)⟩
  pushTo k t := (pushW (pushW (pushW (pushW (pushW t k.w0) k.w1) k.w2) k.w3) k.w4)
  writeAt k t o := (wr (wr (wr (wr (wr t (o + 0) k.w0) (o + 8) k.w1) (o + 16) k.w2) (o + 24) k.w3) (o + 32) k.w4)
  eqAt k t o := rd t (o + 0) == k.w0 && rd t (o + 8) == k.w1 && rd t (o + 16) == k.w2 && rd t (o + 24) == k.w3 && rd t (o + 32) == k.w4

instance : PRec TF.WStep.W6 where
  nw := 6
  hacc k h := (hstep (hstep (hstep (hstep (hstep (hstep h k.w0) k.w1) k.w2) k.w3) k.w4) k.w5)
  haccAt t o h := (hstep (hstep (hstep (hstep (hstep (hstep h (rd t (o + 0))) (rd t (o + 8))) (rd t (o + 16))) (rd t (o + 24))) (rd t (o + 32))) (rd t (o + 40)))
  readAt t o := ⟨rd t (o + 0), rd t (o + 8), rd t (o + 16), rd t (o + 24), rd t (o + 32), rd t (o + 40)⟩
  pushTo k t := (pushW (pushW (pushW (pushW (pushW (pushW t k.w0) k.w1) k.w2) k.w3) k.w4) k.w5)
  writeAt k t o := (wr (wr (wr (wr (wr (wr t (o + 0) k.w0) (o + 8) k.w1) (o + 16) k.w2) (o + 24) k.w3) (o + 32) k.w4) (o + 40) k.w5)
  eqAt k t o := rd t (o + 0) == k.w0 && rd t (o + 8) == k.w1 && rd t (o + 16) == k.w2 && rd t (o + 24) == k.w3 && rd t (o + 32) == k.w4 && rd t (o + 40) == k.w5

instance : PRec TF.WStep.W7 where
  nw := 7
  hacc k h := (hstep (hstep (hstep (hstep (hstep (hstep (hstep h k.w0) k.w1) k.w2) k.w3) k.w4) k.w5) k.w6)
  haccAt t o h := (hstep (hstep (hstep (hstep (hstep (hstep (hstep h (rd t (o + 0))) (rd t (o + 8))) (rd t (o + 16))) (rd t (o + 24))) (rd t (o + 32))) (rd t (o + 40))) (rd t (o + 48)))
  readAt t o := ⟨rd t (o + 0), rd t (o + 8), rd t (o + 16), rd t (o + 24), rd t (o + 32), rd t (o + 40), rd t (o + 48)⟩
  pushTo k t := (pushW (pushW (pushW (pushW (pushW (pushW (pushW t k.w0) k.w1) k.w2) k.w3) k.w4) k.w5) k.w6)
  writeAt k t o := (wr (wr (wr (wr (wr (wr (wr t (o + 0) k.w0) (o + 8) k.w1) (o + 16) k.w2) (o + 24) k.w3) (o + 32) k.w4) (o + 40) k.w5) (o + 48) k.w6)
  eqAt k t o := rd t (o + 0) == k.w0 && rd t (o + 8) == k.w1 && rd t (o + 16) == k.w2 && rd t (o + 24) == k.w3 && rd t (o + 32) == k.w4 && rd t (o + 40) == k.w5 && rd t (o + 48) == k.w6

instance : PRec TF.WStep.W8 where
  nw := 8
  hacc k h := (hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep h k.w0) k.w1) k.w2) k.w3) k.w4) k.w5) k.w6) k.w7)
  haccAt t o h := (hstep (hstep (hstep (hstep (hstep (hstep (hstep (hstep h (rd t (o + 0))) (rd t (o + 8))) (rd t (o + 16))) (rd t (o + 24))) (rd t (o + 32))) (rd t (o + 40))) (rd t (o + 48))) (rd t (o + 56)))
  readAt t o := ⟨rd t (o + 0), rd t (o + 8), rd t (o + 16), rd t (o + 24), rd t (o + 32), rd t (o + 40), rd t (o + 48), rd t (o + 56)⟩
  pushTo k t := (pushW (pushW (pushW (pushW (pushW (pushW (pushW (pushW t k.w0) k.w1) k.w2) k.w3) k.w4) k.w5) k.w6) k.w7)
  writeAt k t o := (wr (wr (wr (wr (wr (wr (wr (wr t (o + 0) k.w0) (o + 8) k.w1) (o + 16) k.w2) (o + 24) k.w3) (o + 32) k.w4) (o + 40) k.w5) (o + 48) k.w6) (o + 56) k.w7)
  eqAt k t o := rd t (o + 0) == k.w0 && rd t (o + 8) == k.w1 && rd t (o + 16) == k.w2 && rd t (o + 24) == k.w3 && rd t (o + 32) == k.w4 && rd t (o + 40) == k.w5 && rd t (o + 48) == k.w6 && rd t (o + 56) == k.w7

instance {B : Type} [PRec TF.WStep.W8] [PRec B] : PRec (TF.WStep.W8 × B) where
  nw := 8 + PRec.nw B
  hacc k h := PRec.hacc k.2 (PRec.hacc k.1 h)
  haccAt t o h := PRec.haccAt (K := B) t (o + 64) (PRec.haccAt (K := TF.WStep.W8) t o h)
  readAt t o := (PRec.readAt (K := TF.WStep.W8) t o, PRec.readAt (K := B) t (o + 64))
  pushTo k t := PRec.pushTo k.2 (PRec.pushTo k.1 t)
  writeAt k t o := PRec.writeAt k.2 (PRec.writeAt k.1 t o) (o + 64)
  eqAt k t o := PRec.eqAt k.1 t o && PRec.eqAt k.2 t (o + 64)

namespace PRec
@[inline] def hash {K : Type} [PRec K] (k : K) : UInt64 := hfin (hacc k 0xcbf29ce484222325)
@[inline] def hashAt (K : Type) [PRec K] (t : ByteArray) (o : Nat) : UInt64 := hfin (haccAt (K := K) t o 0xcbf29ce484222325)
@[inline] def toBytes {K : Type} [PRec K] (k : K) : ByteArray := pushTo k (ByteArray.emptyWithCapacity (8 * nw K))
end PRec

/-- V2: flat open addressing, records inline, one flag byte per slot. -/
structure Tbl where
  data : ByteArray
  used : ByteArray
  cap : Nat
  count : Nat

def Tbl.empty (recB cap : Nat) : Tbl := { data := zeros (cap * recB), used := zeros cap, cap, count := 0 }

instance : Inhabited Tbl := ⟨Tbl.empty 8 1⟩

/-- Slot of a hash in a table of capacity `cap` (a power of two below 2^30). -/
@[inline] def slotOf (h : UInt64) (cap : Nat) : Nat := (h &&& 0x3FFFFFFF).toNat &&& (cap - 1)

/-- First slot from `i` that is free, within `f` probes. -/
def freeSlot (used : ByteArray) (mask : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, j => if used.get! j == 0 then some j else freeSlot used mask f ((j + 1) &&& mask)

/-- Rehash the first `n` old slots into the new arrays; `none` if a probe finds no free slot. -/
@[specialize] def growGo (K : Type) [PRec K] (old : Tbl) (recB cap' : Nat) :
    Nat → ByteArray → ByteArray → Option (ByteArray × ByteArray)
  | 0, data, used => some (data, used)
  | n + 1, data, used =>
    if old.used.get! n == 0 then growGo K old recB cap' n data used
    else
      let k : K := PRec.readAt old.data (n * recB)
      match freeSlot used (cap' - 1) cap' (slotOf (PRec.hash k) cap') with
      | none => none
      | some j => growGo K old recB cap' n (PRec.writeAt k data (j * recB)) (used.set! j 1)

@[specialize] def Tbl.grow {K : Type} [PRec K] (t : Tbl) : Option Tbl :=
  let recB := 8 * PRec.nw K
  let cap' := t.cap * 2
  match growGo K t recB cap' t.cap (zeros (cap' * recB)) (zeros cap') with
  | none => none
  | some (data, used) => some { data, used, cap := cap', count := t.count }

/-- Where `k` is or would go: the slot and whether it is free (`true`), within `f` probes. -/
@[specialize] def probe {K : Type} [PRec K] (k : K) (data used : ByteArray) (recB mask : Nat) :
    Nat → Nat → Option (Nat × Bool)
  | 0, _ => none
  | f + 1, i =>
    if used.get! i == 0 then some (i, true)
    else if PRec.eqAt k data (i * recB) then some (i, false)
    else probe k data used recB mask f ((i + 1) &&& mask)

/-- Put `k` in the table if it is not there; `true` when it was new, `none` when a probe found neither
the key nor a free slot. -/
@[specialize] def Tbl.place {K : Type} [PRec K] (t : Tbl) (k : K) : Option (Tbl × Bool) :=
  let recB := 8 * PRec.nw K
  match probe k t.data t.used recB (t.cap - 1) t.cap (slotOf (PRec.hash k) t.cap) with
  | none => none
  | some (i, true) =>
    some ({ t with data := PRec.writeAt k t.data (i * recB), used := t.used.set! i 1, count := t.count + 1 }, true)
  | some (_, false) => some (t, false)

/-- Insert `k`, growing first when the table is half full. -/
@[specialize] def Tbl.insert {K : Type} [PRec K] (t : Tbl) (k : K) : Option (Tbl × Bool) :=
  match (if (t.count + 1) * 2 > t.cap then Tbl.grow (K := K) t else some t) with
  | none => none
  | some t => Tbl.place t k

/-- Insert every record of every bucket into one table; the records that were new, in order.
`none`: an insert found no free slot. -/
@[specialize] def insertAll {K : Type} [PRec K] (t : Tbl) (buckets : Array (Array K)) : Option (Tbl × Array K) :=
  buckets.foldl (fun st b => b.foldl (fun st k =>
    match st with
    | none => none
    | some (t, fresh) =>
      match Tbl.insert (K := K) t k with
      | none => none
      | some (t', isNew) => some (t', if isNew then fresh.push k else fresh)) st) (some (t, #[]))

/-- The shard (table) a record lives in. -/
@[inline] def shardOf {K : Type} [PRec K] (nSh : Nat) (k : K) : Nat := ((PRec.hash k >>> 40).toNat) % nSh

structure Result where
  distinct : Nat
  levels : Nat
  ok : Bool
  /-- the search ran out of fuel or of table: no verdict at all -/
  unknown : Bool
  totalNs : Nat
  expandNs : Nat
  mergeNs : Nat
  succs : Nat

/-- Check and expand `f` records of the frontier from `j` on: whether all passed, and the buckets. -/
@[specialize] def runRange {K : Type} [Inhabited K] (step : K → Array (Array K) → Bool × Array (Array K))
    (frontier : Array K) : Nat → Nat → Bool → Array (Array K) → Bool × Array (Array K)
  | 0, _, g, acc => (g, acc)
  | f + 1, j, g, acc =>
    let r := step frontier[j]! acc
    runRange step frontier f (j + 1) (g && r.1) r.2

/-- The chunk `c` of the batch `[lo, hi)`, cut into pieces of `size` records. -/
@[specialize] def runChunk {K : Type} [Inhabited K] (nSh : Nat) (step : K → Array (Array K) → Bool × Array (Array K))
    (frontier : Array K) (lo hi size c : Nat) : Bool × Array (Array K) :=
  runRange step frontier (min hi (lo + (c + 1) * size) - (lo + c * size)) (lo + c * size) true
    (Array.replicate nSh #[])

/-- One expanded batch: for each chunk of the frontier slice `[lo, hi)`, whether every record passed
its check, and the successors, in the bucket of their shard. -/
@[specialize] def expandBatch {K : Type} [PRec K] [Inhabited K] (threads nSh : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) (frontier : Array K) (lo hi : Nat) :
    Array (Bool × Array (Array K)) :=
  let nChunks := if threads ≤ 1 then 1 else threads * 4
  let size := (hi - lo + nChunks - 1) / nChunks
  if threads ≤ 1 then #[runChunk nSh step frontier lo hi size 0]
  else ((Array.range nChunks).map fun c => Task.spawn (prio := .dedicated) fun _ => runChunk nSh step frontier lo hi size c).map Task.get

/-- Collect the shards' results in order; any failed shard fails the batch. -/
def comb {K : Type} (st : Option (Array Tbl × Array K)) (r : Option (Tbl × Array K)) : Option (Array Tbl × Array K) :=
  match st, r with
  | some (ts, fr), some (t, f) => some (ts.push t, fr ++ f)
  | _, _ => none

/-- Merge one expanded batch: shard `i` takes the records every chunk put in bucket `i`; the new records
are collected shard by shard. -/
@[specialize] def mergeBatch {K : Type} [PRec K] (threads : Nat) (shards : Array Tbl)
    (outs : Array (Bool × Array (Array K))) : Option (Array Tbl × Array K) :=
  -- each table is handed to its merge by value, so it is updated in place
  let rs : Array (Option (Tbl × Array K)) :=
    if threads ≤ 1 then shards.mapIdx fun i t => insertAll t (outs.map fun o => o.2[i]!)
    else (shards.mapIdx fun i t => Task.spawn (prio := .dedicated) fun _ => insertAll t (outs.map fun o => o.2[i]!)).map Task.get
  rs.foldl comb (some (#[], #[]))

/-- The answer of the pure loop. -/
inductive Verdict | done | violation | unknown

/-- The loop, pure. `fuel` bounds the number of batches; running out of it is `unknown`. -/
@[specialize] def core {K : Type} [PRec K] [Inhabited K] (threads nSh batch : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) :
    Nat → Array Tbl → Array K → Nat → Array K → Nat → Verdict × Array Tbl × Nat
  | 0, shards, front, lo, next, levels =>
    if lo ≥ front.size && next.isEmpty then (.done, shards, levels) else (.unknown, shards, levels)
  | n + 1, shards, front, lo, next, levels =>
    if lo ≥ front.size then
      if next.isEmpty then (.done, shards, levels) else core threads nSh batch step n shards next 0 #[] (levels + 1)
    else
      let hi := min front.size (lo + batch)
      let outs := expandBatch threads nSh step front lo hi
      if outs.any (fun o => !o.1) then (.violation, shards, levels)
      else match mergeBatch threads shards outs with
        | none => (.unknown, #[], levels)
        | some (shards', fresh) => core threads nSh batch step n shards' front hi (next ++ fresh) levels

/-- The start: the initial records merged into fresh tables. -/
@[specialize] def startShards {K : Type} [PRec K] (nSh cap0 : Nat) (init : Array K) :
    Option (Array Tbl × Array K) :=
  let empty : Array (Array K) := Array.replicate nSh #[]
  let b0 := init.foldl (fun a k => a.modify (shardOf nSh k) (·.push k)) empty
  let shards : Array Tbl := Array.replicate nSh (Tbl.empty (8 * PRec.nw K) cap0)
  mergeBatch 1 shards #[(true, b0)]

/-- The whole search, pure: `none` when the start failed. -/
@[specialize] def search {K : Type} [PRec K] [Inhabited K] (threads nSh batch cap0 fuel : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) (init : Array K) :
    Option (Verdict × Array Tbl × Nat) :=
  match startShards nSh cap0 init with
  | none => none
  | some (shards, front) => some (core threads nSh batch step fuel shards front 0 #[] 0)

/-- The successors of one expansion that count: the packed outcomes `outs` of a record, each read by
`succOf` as a successor record or `none` (an error or an overflow), and `keep` the state
constraints. The count and the buckets, as the loop's step accumulates them. -/
@[inline] def keptFold {K α : Type} [PRec K] (nSh : Nat) (succOf : α → Option K) (keep : K → Bool)
    (outs : List α) (acc : Array (Array K)) : Nat × Array (Array K) :=
  outs.foldl (fun r p => match succOf p with
    | some k' => if keep k' then (r.1 + 1, r.2.modify (shardOf nSh k') (·.push k')) else r
    | none => r) (0, acc)

/-- The step of a packed model. `outs k0` are the packed outcomes of all its actions. A record whose
outcomes include an error or an overflow fails its check; otherwise it passes when its state is
fine (`sOk`) and it has a kept successor or is allowed to end (`term`). -/
@[inline] def mkStep {K α : Type} [PRec K] (nSh : Nat) (outs : K → List α) (succOf : α → Option K)
    (keep : K → Bool) (sOk : K → Bool) (term : K → Bool) (k0 : K) (acc : Array (Array K)) :
    Bool × Array (Array K) :=
  let os := outs k0
  if os.any (fun p => (succOf p).isNone) then (false, acc)
  else
    let r := keptFold nSh succOf keep os acc
    (sOk k0 && (r.1 > 0 || term k0), r.2)

/-- The loop. `step k acc` checks `k`, and pushes its successors into the per-shard buckets `acc`;
its `Bool` is false on a violation. Everything but the clock is the pure `search`. -/
@[specialize] def bfs {K : Type} [PRec K] [Inhabited K] (threads nSh : Nat)
    (step : K → Array (Array K) → Bool × Array (Array K)) (init : Array K) (cap0 : Nat := 1024)
    (batch : Nat := 262144) (fuel : Nat := 1 <<< 62) : IO Result := do
  let t0 ← IO.monoNanosNow
  let r ← IO.lazyPure fun _ => search threads nSh batch cap0 fuel step init
  let t1 ← IO.monoNanosNow
  match r with
  | some (v, shards, levels) =>
    let distinct := shards.foldl (fun a s => a + s.count) 0
    return { distinct, levels, ok := (match v with | .done => true | _ => false),
             unknown := (match v with | .unknown => true | _ => false), totalNs := t1 - t0,
             expandNs := 0, mergeNs := 0, succs := 0 }
  | none => return { distinct := 0, levels := 0, ok := false, unknown := true, totalNs := t1 - t0, expandNs := 0, mergeNs := 0, succs := 0 }

end TF.PLoop
