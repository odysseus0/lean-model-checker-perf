import Lake
open Lake DSL

package bench where
  buildType := .release

lean_exe natural where root := `Natural
lean_exe naturalSized where root := `NaturalSized
lean_exe naturalMT where root := `NaturalMT
lean_exe packedHash where root := `PackedHash
lean_exe packed where root := `Packed
lean_exe packedBytes where root := `PackedBytes
lean_exe packedU64 where root := `PackedU64
lean_exe packedNat where root := `PackedNat
lean_exe packedPair where root := `PackedPair
lean_exe packedFloat where root := `PackedFloat
lean_exe packedShared where root := `PackedShared
lean_exe packedGeneric where root := `PackedGeneric
lean_exe packedGenericSpec where root := `PackedGenericSpec
lean_exe packedGenericFold where root := `PackedGenericFold
lean_exe packedGenericForIn where root := `PackedGenericForIn
lean_exe parallelU64 where root := `ParallelU64
lean_exe parallelOwned where root := `ParallelOwned
lean_exe sharedRead where root := `SharedRead
lean_exe packedGenericIter where root := `PackedGenericIter
lean_lib Layout where roots := #[`Layout]

require counters from "counters"
