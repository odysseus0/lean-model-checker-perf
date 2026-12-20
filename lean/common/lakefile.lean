import Lake
open Lake DSL

package common

@[default_target] lean_lib Common where
  roots := #[`PackedState, `PackedLoopProof, `PetersonModel]
