# The main theorems without hypotheses: `lake build PronicHeights`, 25 December 2026

This report covers the files that were added to `formal/` in December 2026: `Pronic/*.lean` (19 files),
`Pronic.lean` and `Review/PronicHeights.lean`. The development of Theorem A, on which the last file rests, was
compiled and audited in October (`theorem_A_2026-10.md`).

Machine: MacBook Pro with Apple M4 Max; the commands ran in a Linux virtual machine on it (Ubuntu 22.04, arm64,
4 cores, 8 GB). Lean 4.19.0 (`aarch64-unknown-linux-gnu`, commit `6caaee842e94`), Mathlib commit `c44e0c8`.
The compiled files of October, from the same laptop, were read and not changed; the new files were written
elsewhere.

## 1. The compiled files of October belong to these sources

The SHA-256 sums of the 1,191 files of `formal/ArithmeticTopology` were compared with the directory in which
they were compiled in October: identical. Lake compares every compiled file with its source and its imports:

| command | result |
|---|---|
| `lake build --no-build AllRoots` | `Build completed successfully.` Nothing to compile; 3,754 jobs, all 1,191 modules |
| `lake build --no-build ShortVersion` | `Build completed successfully.` Nothing to compile; 3,387 jobs |

## 2. The build

| command | result |
|---|---|
| `lake build --wfail PronicHeights` | `Build completed successfully.` 3,415 jobs; 23 modules compiled: 18 of `Pronic`, `Review.PronicHeights`, and four of Mathlib that the development of October does not use. 0 errors, 0 warnings; about 5 minutes |
| `lake build --wfail Pronic PronicHeights` | adds `Pronic.OneLine` and `Pronic`; 0 errors, 0 warnings |

The four modules of Mathlib are `Data.List.GetD`, `Analysis.Asymptotics.SpecificAsymptotics`,
`Analysis.Complex.RemovableSingularity` and `Analysis.Complex.LocallyUniformLimit`. The last lines of the log
of the main theorems:

```
Review/PronicHeights.lean:101:0: 'PronicHeights.proposition_2_4' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:102:0: 'PronicHeights.pronicContinuation' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:103:0: 'PronicHeights.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:104:0: 'PronicHeights.corollary_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:105:0: 'PronicHeights.theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:106:0: 'PronicHeights.theorem_C' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:107:0: 'PronicHeights.theorem_D_i' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:108:0: 'PronicHeights.theorem_D_i_active' depends on axioms: [propext, Classical.choice, Quot.sound]
Review/PronicHeights.lean:109:0: 'PronicHeights.realPoints' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully.
```

## 3. Audits

**Axioms** (`formal/scripts/AxiomAudit.lean` repeats this audit). Starting from every declaration of the modules on which `Review/PronicHeights.lean` and `Pronic.lean`
rest, and going through everything that they use:

| modules | declarations | theorems |
|---|---|---|
| `ArithmeticTopology`: 829 | 49,212 | 39,148 |
| `Pronic`: 20 | 945 | 734 |
| `Review`: 2 | 67 | 54 |

The dependency closure has 94,639 constants. Axioms reached: `propext`, `Classical.choice`, `Quot.sound`.
As in the audit of October, the auxiliary constants of Lean's code generator are left out; they are marked
`unsafe`, and no proof can use them.

**Kernel replay.** `lean4checker` (tag `v4.19.0`, run through Lean's interpreter as in October) adds the
declarations of a module again to the environment of its imports and checks them with the kernel. It rejects
the negative control `Lean4CheckerTests.AddFalse`, and it accepts `Review.PronicHeights` and the 19 modules
`Pronic.*`. The modules of `ArithmeticTopology` and `Review.ShortVersion` were replayed in October.

## 4. A second platform

`lake build --wfail Pronic` on Linux x86-64 (two cores), with Mathlib from its cache: `Build completed
successfully.` 2,647 jobs. It compiles the 20 modules of `Pronic`; the 66 modules of `ArithmeticTopology` that
they use had been compiled there before from the same sources. 0 errors, 0 warnings.

## 5. The complete build from the sources

The workflow `.github/workflows/formal.yml` compiled everything on GitHub's machines (Linux, x86-64), starting
from the sources and the compiled Mathlib alone:
[run 51775337326](https://github.com/espigule/pronic-heights-lean/actions/runs/51775337326), 25 December 2026,
commit `bbd4049`, 2 h 56 min. `lake build --wfail Pronic PronicHeights`: `Build completed successfully.` The axiom
audit, the source scan and the check of the nine main theorems passed. The later commits of that day change
comments, documentation and the audit script, and no definition, statement or proof.

A second complete run, [run 51840941043](https://github.com/espigule/pronic-heights-lean/actions/runs/51840941043),
from the evening of 25 December to 26 December 2026, commit `a7958ed`, 4 h 20 min, used the present Lean files and the
present audit script. `Build completed successfully.`, and the same checks passed. The script now prints both ways
of counting. The 851 modules have 49,492 different declarations, 39,204 of them theorems. Lean generates equation
lemmas such as `f.eq_1` where a proof first needs them, so modules that do not import each other can store the same
lemma; counted with every stored copy there are 50,224 declarations, 39,936 of them theorems, as in section 3. The
dependency closure has 94,629 constants; the earlier script of section 3 counted 94,639.
