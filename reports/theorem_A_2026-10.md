# The development of Theorem A: builds and checks, October 2026

This report covers `formal/ArithmeticTopology` (1,191 modules), `formal/AllRoots.lean`,
`formal/Review/MainTheorem.lean` and `formal/Review/ShortVersion.lean`. The files that were added in December
have their own report, `pronic_heights_2026-12-25.md`.

Lean 4.19.0 (commit `6caaee842e94`) and Mathlib commit `c44e0c8`.

## 1. Builds

The modules were compiled completely twice: on 1 October 2026 on Linux (x86-64, in emulation) and on
21 October 2026 on macOS 26 (Apple M4 Max with 16 cores and 64 GB, arm64), where Mathlib was compiled from its
sources too.

| command, on 21 and 22 October | result |
|---|---|
| `LEAN_NUM_THREADS=8 lake build --wfail ArithmeticTopology` | 3,760 jobs; no errors, no warnings; 62 min 27 s, 7 h 47 min of processor time |
| `lake build --wfail ArithmeticTopology AllRoots Review` | adds `AllRoots`, which imports the 52 modules that no other module imports, and `Review.MainTheorem` |
| `lake build --wfail ShortVersion` | 3,387 jobs; adds `Review.ShortVersion`; no warnings |
| the same commands again | nothing to compile |

The build logs contain none of the words `sorryAx`, `ofReduceBool`, `trustCompiler`, `warning:` and `error:`.
Lean reports for every theorem of the two `Review` files that it depends on `propext`, `Classical.choice` and
`Quot.sound`, or on a part of these three axioms.

## 2. Axiom audit

A Lean script started from all 81,324 declarations of the project (55,369 of them theorems) and went through the
126,214 constants on which they depend, those of Mathlib and of Lean's core library included. The axioms that it
met are `propext`, `Classical.choice` and `Quot.sound`. Its output is in `axiom_audit_2026-10.txt`. It covers the
modules listed above and two modules that are not in this repository, because nothing here uses them. The script
`formal/scripts/AxiomAudit.lean` does the same for the main theorems and everything behind them.

## 3. Kernel replay

`lean4checker` (tag `v4.19.0`, commit `e11f65c`) adds the declarations of every compiled module again to the
environment of its imports and checks them with the kernel. It was run through Lean's interpreter, because
macOS 26 does not load executables linked by this version of Lean.

| step | result |
|---|---|
| negative control: `Lean4CheckerTests.AddFalse`, which smuggles a proof of `False` past the kernel | rejected, as it must be |
| all modules of `ArithmeticTopology`, `Review.MainTheorem` and `Review.ShortVersion` | accepted; about 28 minutes with four threads |

The slower replay from an empty environment (`--fresh`) was not run.

## 4. Source scan

`source_scan.txt` is the output of `formal/scripts/scan_sources.py` for the files of `formal/` as they are in this
repository: no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial def`,
`opaque`, `run_cmd` or `#eval`, and no option that switches off the kernel.
