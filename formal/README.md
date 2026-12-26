# Theorem A with its certificates, and all theorems without hypotheses

A Lake project for **Lean 4.19.0 and Mathlib commit `c44e0c8`**.

| path | contents |
|---|---|
| `ArithmeticTopology/` | the 1,191 modules of the development of Theorem A, unchanged since the complete builds of October 2026 (`SOURCES.sha256`) |
| `Pronic/`, `Pronic.lean` | the 24 files on the nonpronic heights and on Sections 2, 4 and 7 of the paper, the same text as in `../modern/Pronic` |
| `Gaps/`, `Gaps.lean` | the 33 files on Theorem E, the same text as in `../modern/Gaps` |
| `Review/ShortVersion.lean`, `Review/MainTheorem.lean` | the headline statements of the development of Theorem A, with self-contained definitions |
| `Review/PronicHeights.lean` | Theorems A to E and Corollaries 1.1 to 1.3 of the paper and results of Sections 2 to 5, without hypotheses |
| `AllRoots.lean` | imports the 52 modules that no other module imports, and so the whole development |
| `scripts/` | `AxiomAudit.lean`, the axioms of the main theorems and of everything behind them; `scan_sources.py`, a search for `sorry` and its relatives |

## Build

```
lake exe cache get
lake build Pronic Gaps PronicHeights
lake env lean scripts/AxiomAudit.lean
python3 scripts/scan_sources.py
```

This compiles 833 modules of `ArithmeticTopology`, the files of `Pronic` and `Gaps` and the two files
`Review/ShortVersion.lean` and `Review/PronicHeights.lean`. `lake build AllRoots` compiles all 1,191
modules of `ArithmeticTopology`. In October 2026 they took 62 minutes on a laptop with 16 cores (7 h 47 min
of processor time), with a compiled Mathlib. `lake build PronicHeights` ends with the axioms of the main
theorems: `propext`, `Classical.choice` and `Quot.sound`, and nothing else.

In a directory that still has the compiled files of October it is enough to add `Pronic/`, `Pronic.lean`,
`Gaps/`, `Gaps.lean` and `Review/PronicHeights.lean`, to replace `lakefile.lean`, and to run
`lake build PronicHeights`. Lake then compiles only the new files and four small modules of Mathlib, in about
a quarter of an hour.

## What has been compiled

- **The 1,191 modules:** twice completely, on 1 October 2026 (Linux, x86-64) and on 21 October 2026 (macOS,
  arm64). `Review/ShortVersion.lean`: on 22 October 2026.
- **Theorems A to D without hypotheses:** on 25 December 2026, `lake build --wfail PronicHeights` on top of the
  compiled files of 21–22 October. No errors, no warnings. Lean reports for each of the nine theorems of
  `Review/PronicHeights.lean`: `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Before that build, Lake confirmed that the compiled files of October belong to the sources in this directory
  (`lake build --no-build AllRoots` and `lake build --no-build ShortVersion`).
- **From the sources alone, Theorems A to D:** the workflow `../.github/workflows/formal.yml` compiled everything on GitHub's
  machines (Linux, x86-64), twice: on 25 December 2026 in about three hours
  ([run](https://github.com/espigule/pronic-heights-lean/actions/runs/51775337326)), and in the night to
  26 December in four hours and twenty minutes ([run](https://github.com/espigule/pronic-heights-lean/actions/runs/51840941043)).
- **All theorems, with Theorem E and the results of Sections 2 to 5:** the same workflow compiled the present files
  from the sources alone on 26 December 2026, in three hours and twenty-five minutes
  ([run](https://github.com/espigule/pronic-heights-lean/actions/runs/51974118517)). No errors, no warnings. Each of the
  23 theorems of `Review/PronicHeights.lean` depends on the three standard axioms only.

The details are in `../reports/theorem_A_2026-10.md` and, for the main theorems, in
`../reports/pronic_heights_2026-12-25.md` and `../reports/pronic_heights_2026-12-26.md`.
