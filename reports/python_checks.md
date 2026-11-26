# Independent Python checks — results

Run on 2026-10-21 from a fresh clone of this repository, macOS 26
(Apple M4 Max), Python 3.12.9 with numpy 2.3.5, sympy 1.14.0, mpmath 1.3.0
(`requirements-verification.txt`).

## Certificate suites of the classification (`verify_submission.py --jobs 3`)

| suite | scope | result | time |
|---|---|---|---|
| full_saturation | terminal hierarchy, Appendix A (incl. 313 finite cases) | PASSED | 249.8 s |
| tribonacci_full | height two (five-symbol) proof data | PASSED | 309.3 s |
| order_seven_compact_full | height-six compact strip | PASSED | 87.3 s |
| core_separators_small_orders_binary | separators, small heights, binary case | PASSED | 35.0 s |
| order_seven_terminal | height-six terminal and central-phase covers | PASSED | 46.8 s |

Driver verdict: `SUBMISSION COMPUTATIONAL REPLAY: PASSED` (wall time 5 min 10 s).

## Checks of the results added on 11 Oct 2026 (`presentation/checks/`)

| check | result |
|---|---|
| check_visual_examples.py | PASS: 38 exact example/constant checks; 55 unique non-real root disks (Rouché) |
| check_new_identities.py (SymPy) | PASS: 42 symbolic identity/bound checks; 104 finite template pairs |
| check_new_identities_independent.py (standard library) | PASS: 43 independent exact checks |
