# Exact checks for Section 6

Three short Python programs in exact arithmetic. They accept or reject the data they contain;
they do not search. The same files are the group `branching` of the computational companion.

- `check_tables.py` (standard library): the two branching tables at the heights 9 and 25,
  Proposition S4.10 of the supplement, used in Proposition 6.9.
- `check_table_one.py` (standard library): the seven explicit series of Table 1, Proposition 6.8.
- `check_uniform.py` (needs sympy): the inequalities in the proof of Proposition 6.7 for all
  `q ≥ 8`, and those of Lemmas 6.2 and 6.3.

Propositions 6.7, 6.8 and 6.9 are also proved in Lean in `modern/`, without these programs.

    python3 check_tables.py && python3 check_table_one.py && python3 check_uniform.py

Each program ends with the number of checks and exits with status 0 if all of them pass.
