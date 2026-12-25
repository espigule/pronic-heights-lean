import Lake
open Lake DSL

/-!
Lake project for the Lean 4 development accompanying
"Arithmetic topology of roots of bounded-height integer polynomials".

* `ArithmeticTopology`: exactly the 1,191 modules of the accepted 1 Oct 2026
  fresh build (source hashes: `../SOURCES.sha256`). As in that build, no Lean
  options beyond core defaults are set, and each module is compiled with
  `--threads=1`.
* `AllRoots`: one module importing the 52 root modules of the import graph,
  used for whole-development checks (axioms, kernel replay).
* `Review`: the human-readable statement file (`Review/MainTheorem.lean`).
* `ShortVersion`: the headline statements of the short journal version, restated
  in its notation (`Review/ShortVersion.lean`; added 22 Oct 2026).
* `Pronic`: the 19 modules on the nonpronic heights, the same files as in
  `../modern/Pronic` (added 25 Dec 2026).
* `PronicHeights`: the theorems of the published version, from both halves
  (`Review/PronicHeights.lean`; added 25 Dec 2026).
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

lean_lib PronicHeights where
  roots := #[`Review.PronicHeights]
