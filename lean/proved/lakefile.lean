import Lake
open Lake DSL
package pt
@[default_target] lean_lib PT where
  roots := #[`PackedLoop, `PackedLoopTable, `PackedDriver, `PackedDriverProof, `PetersonRefine, `PackedProved, `PackedProvedSound]

lean_exe packedproved where
  root := `PackedProved
  moreLeancArgs := #["-O3"]

lean_exe packedshared where
  root := `PackedProvedShared
  moreLeancArgs := #["-O3"]

lean_exe packedinplace where
  root := `PackedProvedInPlace
  moreLeancArgs := #["-O3"]

require common from "../common"
require counters from "../counters"
