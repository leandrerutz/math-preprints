import Lake
open Lake DSL

package «bermond» where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.8.0"

@[default_target]
lean_lib Bermond where
  roots := #[`Bermond, `Orders, `SmallRank]

