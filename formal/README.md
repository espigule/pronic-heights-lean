# Theorem A with its certificates, and Theorems A to D without hypotheses

A Lake project for **Lean 4.19.0 and Mathlib commit `c44e0c8`**.

| path | contents |
|---|---|
| `ArithmeticTopology/` | the 1,191 modules of the development of Theorem A, unchanged since the complete builds of October 2026 (`SOURCES.sha256`) |
| `Pronic/`, `Pronic.lean` | the 19 files on the nonpronic heights, the same text as in `../modern/Pronic` |
| `Review/ShortVersion.lean`, `Review/MainTheorem.lean` | the headline statements of the development of Theorem A, with self-contained definitions |
| `Review/PronicHeights.lean` | Theorems A–C, Corollary 1.1 and Theorem D for `h ≥ 5` of the paper, without hypotheses |
| `AllRoots.lean` | imports the 52 modules that no other module imports, and so the whole development |
| `scripts/` | `AxiomAudit.lean`, the axioms of the main theorems and of everything behind them; `scan_sources.py`, a search for `sorry` and its relatives |

## Build

```
lake exe cache get
lake build Pronic PronicHeights
lake env lean scripts/AxiomAudit.lean
python3 scripts/scan_sources.py
```

This compiles 829 modules of `ArithmeticTopology`, the files of `Pronic` and the two files
`Review/ShortVersion.lean` and `Review/PronicHeights.lean`. `lake build AllRoots` compiles all 1,191
modules of `ArithmeticTopology`. In October 2026 they took 62 minutes on a laptop with 16 cores (7 h 47 min
of processor time), with a compiled Mathlib. `lake build PronicHeights` ends with the axioms of the main
theorems: `propext`, `Classical.choice` and `Quot.sound`, and nothing else.

In a directory that still has the compiled files of October it is enough to add `Pronic/`, `Pronic.lean`
and `Review/PronicHeights.lean`, to replace `lakefile.lean`, and to run `lake build PronicHeights`. Lake then
compiles only the new files and four small modules of Mathlib, in about five minutes on four cores.

## What has been compiled

- **The 1,191 modules:** twice completely, on 1 October 2026 (Linux, x86-64) and on 21 October 2026 (macOS,
  arm64). `Review/ShortVersion.lean`: on 22 October 2026.
- **Theorems A to D without hypotheses:** on 25 December 2026, `lake build --wfail PronicHeights` on top of the
  compiled files of 21–22 October. No errors, no warnings. Lean reports for each of the nine theorems of
  `Review/PronicHeights.lean`: `depends on axioms: [propext, Classical.choice, Quot.sound]`.
- Before that build, Lake confirmed that the compiled files of October belong to the sources in this directory
  (`lake build --no-build AllRoots` and `lake build --no-build ShortVersion`).
- **From the sources alone:** the workflow `../.github/workflows/formal.yml` compiled everything on GitHub's
  machines (Linux, x86-64), twice: on 25 December 2026 in about three hours
  ([run](https://github.com/espigule/pronic-heights-lean/actions/runs/51775337326)), and in the night to
  26 December in four hours and twenty minutes ([run](https://github.com/espigule/pronic-heights-lean/actions/runs/51840941043)).

The details are in `../reports/theorem_A_2026-10.md` and, for the main theorems, in
`../reports/pronic_heights_2026-12-25.md`.
