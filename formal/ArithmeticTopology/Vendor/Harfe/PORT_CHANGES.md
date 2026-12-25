# Cubical Brouwer compatibility port

These three modules adapt harfe/fixed-point-theorems-lean4 at exact source
commit 11a9f041246d28374edae384241757f9a0cbd5e4, originally Lean 4.21.0-rc3.
The project retains Lean 4.19.0 and the mathlib commit in PROVENANCE.json.
The exact upstream MIT license is included; its source commit is recorded.

Changes isolate names/imports under ArithmeticTopology.Vendor.Harfe, remove
unused SimpleGraph imports, add finite-cardinality/finite-range imports,
use the older Fin.ofNat' API, make intended natural-value comparisons and
finite endpoint coercions explicit, supply the range Fintype instance,
replace one unavailable conditional simplifier by split_ifs and one numeral
simplifier by omega, and use the older Finset.not_mem_empty name. No theorem
has acquired a new hypothesis. UPSTREAM_DIFF.patch contains every change.

The main result is a fixed point for every continuous self-map of the actual
closed unit cube. Cubical Sperner parity, complete simplex existence, finite
approximation, and compactness are proved. There are no custom axioms,
sorry/admit placeholders, native_decide calls, or unsafe declarations.
The source occurrence axiomOfChoice is standard Lean classical choice.
Fresh build and axiom logs, rather than this explanatory note, determine
verification status.
