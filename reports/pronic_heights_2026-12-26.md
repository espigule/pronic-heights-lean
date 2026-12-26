# All theorems of the paper: the checks of 26 December 2026

This report covers the Lean files of commit `a9f92ac` (26 December 2026): `Pronic/*.lean` (24 files), `Gaps/*.lean`
(33 files), and `Review/PronicHeights.lean`, which proves the theorems without hypotheses. The files of
`ArithmeticTopology` are those of the earlier reports (`theorem_A_2026-10.md`, `pronic_heights_2026-12-25.md`).

New since 25 December: Theorem E, Corollaries 1.2 and 1.3, and the results of Sections 2 to 7 in the form in which the
paper states them (`../STATEMENTS.md`).

## 1. `modern/`, Lean 4.37.1 and Mathlib v4.37.1

Machine: Linux, x86-64, two cores, 15 GB. Mathlib comes from its cache.

| check | command | result |
|---|---|---|
| build from a fresh clone | `lake build` | `Build completed successfully (7668 jobs).` No errors, no warnings; 6 min 57 s |
| axioms | `lake env lean scripts/Axioms.lean` | all 4,446 declarations (3,523 theorems) of the 123 modules use only `propext`, `Classical.choice` and `Quot.sound` |
| kernel replay | `sh scripts/check_kernel.sh` | `leanchecker` accepts each of the 123 modules |
| external checker | `sh scripts/check_external.sh` | nanoda 0.4.31 accepts the main results with everything on which they depend: `Checked 56554 declarations with no errors` |

The logs are in `../modern/reports/`.

## 2. `formal/`, Lean 4.19.0 and Mathlib commit `c44e0c8`

`Pronic/`, `Gaps/`, `Pronic.lean` and `Gaps.lean` are the same files, byte by byte, as in `modern/`. On the machine of
Section 1, `lake build Pronic` and `lake build Gaps` finish without errors and without warnings.

`python3 scripts/scan_sources.py` reads the Lean files of `formal/`, with comments left out. None of the constructs that
could bypass the kernel occurs (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` and others;
the table is `source_scan.txt`).

## 3. The complete build from the sources

The workflow `.github/workflows/formal.yml` compiles Theorem A with its certificates, `Pronic`, `Gaps` and
`Review/PronicHeights.lean` on GitHub's machines (Linux, x86-64), from the sources and the compiled Mathlib alone. It then
repeats the axiom audit and the source scan, and checks that each of the 23 theorems of `Review/PronicHeights.lean`
depends on the three standard axioms only.

[Run 51974118517](https://github.com/espigule/pronic-heights-lean/actions/runs/51974118517), 26 December 2026,
commit `a9f92ac`, 3 h 25 min:

| step | result |
|---|---|
| `lake build --wfail Pronic Gaps PronicHeights` | `Build completed successfully.` No errors, no warnings |
| `lake env lean scripts/AxiomAudit.lean` | `audit passed`: 894 modules, 51,553 declarations (40,768 theorems); 96,868 constants with everything on which they depend; axioms `propext`, `Classical.choice`, `Quot.sound` |
| `python3 scripts/scan_sources.py` | `SCAN PASSED`, 1,254 files |
| `lake env lean Review/PronicHeights.lean` | each of the 23 theorems: `depends on axioms: [propext, Classical.choice, Quot.sound]` |

As in the earlier audits, the auxiliary constants of Lean's code generator are left out; they are marked `unsafe`, and no
proof can use them. The later commits of that day change documentation and reports, and no Lean file.
