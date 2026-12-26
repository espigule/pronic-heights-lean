import Lake
open Lake DSL

/-!
Lake project for Theorem A of the paper and for its main theorems without hypotheses.

* `ArithmeticTopology`: the 1,191 modules of the development of Theorem A, as they were
  compiled on 1 October 2026 (source hashes: `SOURCES.sha256`). As in that build, no Lean
  options beyond core defaults are set, and each module is compiled with
  `--threads=1`.
* `AllRoots`: one module importing the 52 root modules of the import graph,
  used for whole-development checks (axioms, kernel replay).
* `Review`, `ShortVersion`: the headline statements of this development, with
  self-contained definitions (`Review/MainTheorem.lean`, `Review/ShortVersion.lean`).
* `Pronic`: the 19 modules on the nonpronic heights, the same files as in
  `../modern/Pronic`.
* `Gaps`: the 33 modules on Theorem E, the same files as in `../modern/Gaps`.
* `PronicHeights`: the main theorems of the paper without hypotheses
  (`Review/PronicHeights.lean`).
-/

package arithmetic_topology

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"

@[default_target]
lean_lib ArithmeticTopology where
  globs := #[.submodules `ArithmeticTopology]
  moreLeanArgs := #["--threads=1"]

lean_lib AllRoots where
  roots := #[`AllRoots]

lean_lib Review where
  roots := #[`Review.MainTheorem]

lean_lib ShortVersion where
  roots := #[`Review.ShortVersion]

lean_lib Pronic where
  roots := #[`Pronic]

lean_lib Gaps where
  roots := #[`Gaps]

lean_lib PronicHeights where
  roots := #[`Review.PronicHeights]
