# Independent kernel replay (lean4checker) — 21 Oct 2026

Tool: lean4checker, tag `v4.19.0` (commit e11f65c, matching Lean 4.19.0), run
through Lean's interpreter by `scripts/lean4checker.sh` (linked executables of
the 4.19 toolchain cannot load on macOS 26; the interpreter uses the official
`lean` binary and the same kernel).

| step | result |
|---|---|
| negative control: replay `Lean4CheckerTests.AddFalse`, which smuggles `false : False` past the kernel | rejected (exit code 1), as required |
| positive control: replay `Mathlib.Logic.Basic` | accepted |
| replay of every module matching `ArithmeticTopology.*` and `Review.*` (1,192 + 1 compiled modules): each module's declarations re-added to the environment of its imports and re-checked by the kernel | **passed**, 1,693 s with 4 worker threads |

Mode: lean4checker's default (per-module replay onto imported environments);
the optional single-threaded `--fresh` replay from an empty environment was
not run.

## New modules — 22 Oct 2026

The two modules added after the accepted build were replayed on their own by
`scripts/lean4checker_modules.sh` (new; same tool, default per-module mode and
interpreter workaround as `scripts/lean4checker.sh`, which is unchanged and was not
rerun: the 1,191 frozen modules and their oleans are unchanged, and
`lake build --no-build` reports no work).

| step | result |
|---|---|
| negative control: replay `Lean4CheckerTests.AddFalse` | rejected, as required |
| replay of `ArithmeticTopology.VerticalSeparatorQ4` | **passed**, 12 s (10 s in an earlier identical run) |
| replay of `Review.ShortVersion` | **passed**, 7 s (8 s) |

Command: `scripts/lean4checker_modules.sh ArithmeticTopology.VerticalSeparatorQ4 Review.ShortVersion`
(log in `reports/raw/lean4checker_new_modules.log`).

`Review.ShortVersion` was rebuilt for candidates 2 and 3 of the short version and replayed
again (`scripts/lean4checker_modules.sh Review.ShortVersion`): negative control
rejected, module passed in 6 s (`reports/raw/lean4checker_shortversion_c2.log`).
