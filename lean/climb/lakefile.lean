import Lake
open Lake DSL
package pt
@[default_target] lean_lib PT where
  roots := #[`PackedLoop, `PackedLoopProof, `PackedLoopTable, `PetersonRefine, `PackedPlain, `PackedPlainSound]

lean_exe packedproved where
  root := `PackedProved
  moreLeancArgs := #["-O3"]

lean_exe parallelclimb where
  root := `ParallelClimb
  moreLeancArgs := #["-O3"]

lean_exe packedplain where
  root := `PackedPlain
  moreLeancArgs := #["-O3"]

require counters from "../counters"
