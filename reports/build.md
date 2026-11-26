# Native build — 21 Oct 2026

Machine: Apple M4 Max (16 cores), 64 GB memory, macOS 26 (Darwin 25.6.0).
Toolchain: Lean 4.19.0 (darwin_aarch64, commit 6caaee842e94), Lake 5.0.0;
Mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b) compiled from source
(the Mathlib cache executable cannot run on macOS 26; see README).

| step | result |
|---|---|
| `LEAN_NUM_THREADS=8 lake build --wfail ArithmeticTopology` | 3,760 jobs, all 1,191 modules; 0 errors, 0 warnings; 62 min 27 s wall, 7 h 47 min CPU |
| `lake build --wfail ArithmeticTopology AllRoots Review` | adds `UpperTailStrictRadial`, `AllRoots` (all 52 roots import together without clashes) and `Review.MainTheorem` (all `rfl` bridges hold); 34 s |
| `lake build --wfail ArithmeticTopology.VerticalSeparatorQ4` (22 Oct 2026) | adds the q = 4 vertical-line module; one module compiled, 8.9 s, no warnings; its 14 theorems use only propext, Classical.choice, Quot.sound |
| `lake build --wfail ShortVersion` (22 Oct 2026) | new library `ShortVersion` (root `Review.ShortVersion`, added to `lakefile.lean`); 3,387 jobs, one module compiled, 131.5 s wall (129 s CPU), 0 warnings; its 22 theorems depend on [propext, Classical.choice, Quot.sound] (log: `reports/raw/build_shortversion.log`) |
| `lake build --no-build ArithmeticTopology AllRoots Review` before and after the `lakefile.lean` edit | no work either time: adding the library rebuilt nothing |
| repeated build | no work |
| build logs | 0 occurrences of `sorryAx`, `ofReduceBool`, `trustCompiler`, `warning:`, `error:`; every in-source `#print axioms` result is a subset of {propext, Classical.choice, Quot.sound} |
| `Review.main_theorem`, `Review.dictionary`, `Review.nonreal_regularity` | depend on [propext, Classical.choice, Quot.sound] |

This is a second, independent platform: the accepted 1 Oct 2026 build of the same
1,191 sources ran on Linux (x86-64 under emulation).

## Short-version batch — 22 Oct 2026

Exports and audits rerun once, with the two modules added after the accepted
build (`ArithmeticTopology.VerticalSeparatorQ4`, `Review.ShortVersion`) and the
names of the short journal version. The original scripts are unchanged; the
additions live in new scripts beside them (`scripts/review/short_names.py` lists
the added modules and names). From the repository root, after the build above:

| command | result |
|---|---|
| `python3 scripts/verify_sources.py` | 1,260 Lean files (1,191 modules) and 414 certificate-suite files match; OK |
| `python3 scripts/scan_sources.py` | 1,196 Lean files (adds `VerticalSeparatorQ4.lean`, `Review/ShortVersion.lean`); no forbidden construct (`reports/source_scan.txt`) |
| `cd formal && lake env lean ../scripts/axioms/AxiomUnion.lean` (unchanged audit) | 1,193 project modules imported (1,192 with declarations), 81,262 safe declarations (55,324 theorems), closure of 126,145 constants; axioms reached: Classical.choice, Quot.sound, propext; PASSED; 41 s (`reports/axiom_union.txt`) |
| `cd formal && lake env lean ../scripts/axioms/AxiomUnionShort.lean` (new: also starts from the `Review` modules) | 1,195 modules, 81,326 safe declarations (55,371 theorems), closure of 126,219 constants; same three axioms; PASSED; 31 s (`reports/axiom_union_short.txt`) |
| `python3 scripts/review/export_signatures_short.py` | 1,471 names (1,260 previous + 211 added), 1,471 signatures, 0 missing; 14 s (`reports/signatures.tsv`) |
| `python3 scripts/axioms/print_axioms_short.py` | 1,471 names reported, 0 missing, 0 outside {propext, Classical.choice, Quot.sound}; 532 s (`reports/axioms_per_name.tsv`) |
| `scripts/lean4checker_modules.sh ArithmeticTopology.VerticalSeparatorQ4 Review.ShortVersion` | negative control rejected; both modules replayed and passed (12 s, 7 s) (`reports/lean4checker.md`) |
| `python3 scripts/review/make_statements_short.py` | `review/STATEMENTS_SHORT.md`: 98 statements of the short version, 89 bound, 9 (Appendix A.1, still being written) unmapped; every listed Lean name has a signature |

The previous 1,260 rows of `reports/signatures.tsv` and `reports/axioms_per_name.tsv`
are unchanged byte for byte (the old files are line prefixes of the new ones). The 211
added names are the eight names registered in d6a7a4c (exported now for the first time),
`TerminalFinite.finite_band`, `ProperShapeSeparators.fixed_five_separator`, the
declarations that the short version's `A_certified.tex` marks "to export" (records R3,
R4, R6, R9), the 22 theorems of `Review/ShortVersion.lean`, and every other Lean name of
`review/short/statement_map.json`.

## Short version, candidates 2 and 3 (tag `candidate-3`, f03c106) — 22 Oct 2026

Statements read from the tagged commit (`make_statements_short.py --ref candidate-3`).
`ShortVersion.thresholds` was restated to follow the text of `root:thm:thresholds` since
candidate 2 (DELTA m: max and min written out, and q+1 ∉ 𝒞_{q²} stated); the other
ShortVersion theorems are unchanged. Candidate 3 states `sep:thm:verticalblocks` for
q ≥ 4 (bound to `SubmissionSupplement.VerticalSeparatorQ4.vertical_blocks_from_four`) and
turns `prop:vertical-q4` into a remark.

| command | result |
|---|---|
| `lake build --wfail ShortVersion` | one module compiled, 140.5 s wall, 0 warnings; every ShortVersion theorem depends on [propext, Classical.choice, Quot.sound] (log: `reports/raw/build_shortversion_c2.log`) |
| `scripts/lean4checker_modules.sh Review.ShortVersion` | negative control rejected; `Review.ShortVersion` passed (6 s) |
| `cd formal && lake env lean ../scripts/axioms/AxiomUnionShort.lean` | 1,195 modules, 81,324 safe declarations, closure of 126,214 constants; only propext, Classical.choice, Quot.sound; PASSED (32 s) |
| `python3 scripts/review/export_signatures_short.py` | 1,500 names, 0 missing. Against 58afffb: the signature of `ShortVersion.thresholds` changed, four names of the retired `prop:vertical-q4` binding (`witness_*`, `cut_*`) are no longer listed, and the 1,260 rows of 21 Oct are unchanged |
| `python3 scripts/axioms/print_axioms_short.py` | 1,500 names, 0 missing, 0 outside the three standard axioms (549 s) |
| `python3 scripts/review/make_statements_short.py --ref candidate-3` | 98 statements, all mapped: restated 7, identical 14, equivalent 64, none 13; text drift 0; every Lean name has a signature; ticked 0 |
| `python3 scripts/review/check_statement_map_short.py --ref candidate-3` (new) | 98 entries for 98 statements, fields and DELTA consistent, no text drift, 398 cited names all exported with standard axioms; PASSED |
| `python3 scripts/verify_sources.py`, `scripts/scan_sources.py` | OK; scan passed |
