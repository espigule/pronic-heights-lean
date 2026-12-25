# Connectedness at pronic heights: the main results in current Lean

Bernat Espigulé · Universitat de Girona · version 2.0.0, December 2026

Lean 4 files accompanying

> B. Espigulé, *The closure of the nonreal roots of bounded-height polynomials is connected
> exactly at pronic heights*, [arXiv:2611.14517](https://arxiv.org/abs/2611.14517).

This directory is a Lake project for **Lean 4.37.1 and Mathlib v4.37.1**. With the Mathlib cache,
only its 85 files are compiled, which takes a few minutes. They import only the parts of Mathlib that they
use.

```
lake exe cache get
lake build
lake env lean scripts/Axioms.lean
```

**Two files are enough to see what is proved:** `Pronic/Statements.lean` (definitions and statements,
Mathlib only) and `Pronic/MainResults.lean`.

## Main results

For `h ≥ 1` let `𝒞_h` be the closure of the nonreal roots of nonzero integer polynomials with
coefficients of modulus at most `h` (`Pronic.Spec.C`). The names below are in `Pronic`.

Without hypotheses:

| theorem | content |
|---|---|
| `nonpronic_components` | **Corollary 1.1** at the nonpronic heights: for every `h ≥ 5` that is not pronic, `𝒞_h` has infinitely many connected components with nonempty interior |
| `isPronic_of_isConnected` | **Theorem A** for `h ≥ 5`, one direction: if `𝒞_h` is connected, then `h` is pronic |
| `nonzero_root_closure` | **Theorem A**, last sentence: `𝒵_h ∖ {0}` is connected and locally connected at every height |
| `theorem_B_interior` | **Theorem B** without the statement on the component of the unit circle |
| `theorem_C` | **Theorem C** |
| `theorem_D_i` | **Theorem D(i)** for `h ≥ 5`: the set `𝒟_h` of real double zeros, its complement and `Δ_h` |
| `theorem_D_i_active` | **Theorem D(i)** for `h ≥ 5`: the set `𝒜_h` of real points of `𝒞_h` in `(0,1)`, and its complement |
| `real_slice`, `core_annulus`, `proposition_2_4` | the real points of `𝒵_h`; an annulus in the interior of `𝒞_h`; `𝒞_h` is the closure of its interior (Propositions 2.3 and 2.4) |
| `A_subset_D`, `interval_subset_A` | real points of `𝒞_h` are double zeros; intervals of double zeros are active (Lemmas 2.6 and 2.7) |
| `pronic_double_zero_bound`, `pronic_lower_bound` | at height `q(q-1)` every real double zero has modulus at least `1/q` (Lemma 3.1) |
| `one_line` | the one-line computation `f_{p,N}(1/p) = (h - p(p-1))/((p-1)p^N)` of the introduction |

From `PronicContinuation`, that is, Proposition 3.2 of the paper for `q ≥ 3` (at height `q(q-1)` every
point of `(1/q, 1)` is a double zero):

| theorem | content |
|---|---|
| `pronic_core` | **Proposition 3.3** for `q ≥ 3`: `𝒞_{q(q-1)}` is connected and locally connected, and its real points are `[-q, -1/q] ∪ [1/q, q]` |
| `theorem_A_large` | **Theorem A** for `h ≥ 5` |
| `corollary_1_1_of` | **Corollary 1.1** |
| `theorem_B_of` | **Theorem B** |
| `realPoints_of` | **Theorem D** for `𝒟_h` and `𝒜_h`: for `h ≥ 5` both are the interval `[1/q, 1)` if `h = q(q-1)`, and otherwise both have infinitely many components |

`PronicContinuation` is proved in `../formal`, with Lean 4.19 and several hundred files of exact
certificates. There, `Review/PronicHeights.lean` proves Theorems A to D without hypotheses. Theorem E, on
the real double zeros at the heights 1, 3, 4 and 7, is not formalized.

## Verification

- The kernel of Lean accepts all files. There is no `sorry`, `native_decide` or `admit`, and no new
  axiom: `scripts/Axioms.lean` goes through all 2,199 declarations of the project (1,824 theorems) and fails
  if one of them depends on anything but `propext`, `Classical.choice` and `Quot.sound`
  (`reports/axioms.txt`).
- `leanchecker` replays every module in the kernel (`scripts/check_kernel.sh`, `reports/leanchecker.txt`).
- `nanoda`, an external type checker written in Rust, accepts the main results together with every
  definition and theorem of Mathlib on which they depend, 54,426 declarations in all
  (`scripts/check_external.sh`, `reports/nanoda.txt`).

What remains for a reader is to compare `Pronic/Statements.lean` and the statements of
`Pronic/MainResults.lean` with the paper.

## The files

**`Pronic/`** (19 files, about 7,200 lines) follows the printed proof. The same text compiles with Lean
4.19, in `../formal/Pronic`.

| file | paper | content |
|---|---|---|
| `Statements.lean` | Theorems A–D, Corollary 1.1 | definitions and statements; Corollary 1.1 from Theorems A, B and C |
| `MainResults.lean` | | the main results |
| `PairZeros.lean` | Section 4 | qualifying zeros of integer power series (nonreal, or real and multiple), as a closed relation |
| `Separation.lean` | (4.1), (4.2), Lemma 4.2(i) | the three comparison inequalities; a reference series (`Ref`) is the only admissible series with a multiple zero at its double zero |
| `Blocks.lean` | (4.3), Lemma 4.2(ii) | the separation theorem (`Radius.separation`) |
| `Clopen.lean` | Lemma 4.1 | from polynomial roots to series and back |
| `Components.lean` | Lemma 4.3, Proposition 4.4 | small clopen parts of the core; infinitely many components, singleton components, failure of local connectedness |
| `RationalAnchors.lean` | Corollary 4.5, Theorem 4.6 | the series `(1 - pz)²/(1 - z)` |
| `LiveWitness.lean` | Lemmas 6.2, 6.5, 6.6, Proposition 6.7 | a live witness for every `q ≥ 8`, by following the tree of initial blocks |
| `SquareAnchors.lean` | Lemma 6.4 | the heights `q² - 2`, `q² - 1`, `q²` for `q ≥ 8` |
| `ExplicitAnchors.lean` | Proposition 6.8, Table 1 | thirteen heights with `3 ≤ q ≤ 7`, by explicit series |
| `Branching.lean`, `SquareHeights.lean` | Propositions 6.9 and S4.10 | the heights 9 and 25, by two tables of rational numbers that the kernel evaluates |
| `Dichotomy.lean` | Theorems B and C, Corollary 1.1 | the nonpronic heights, from the separation of components |
| `RealTraces.lean` | Section 7.1 | the completion lemma; `𝒟_h`, its complement and `Δ_h` for `h ≥ 5` |
| `ActiveTraces.lean` | Lemma 2.7, Section 7.1 | the real points `𝒜_h` of the core for `h ≥ 5` |
| `OrbitBound.lean`, `PronicBound.lean` | Lemma 3.1 | the pronic double-zero bound |
| `OneLine.lean` | Section 1.1 | the one-line computation |

**`ArithmeticTopology/`** (66 files, about 12,000 lines) is taken from `../formal/ArithmeticTopology` and
adapted to the current Mathlib. It contains Section 2 of the paper: the passage from polynomials to
power series, the connectedness and local connectedness of the full root closure, and the density of the
interior of `𝒞_h`. The proof of the last statement uses a crossing theorem for compact connected sets in
the plane, which is derived from the cubical Sperner lemma. The adaptation changed about 330 lines (`reports/port.diff`); the lines `#print axioms` at the
end of the original files are left out, because `scripts/Axioms.lean` audits every declaration.
`Vendor/Harfe` has its own license.

## Use of AI systems

The files in `Pronic/` were written in December 2026 by Anthropic Claude (Claude Opus 5.5 and 5.6) at the
author's direction, in sessions that also revised the paper; Claude also adapted the files in
`ArithmeticTopology/`, which were written with the assistance of OpenAI ChatGPT and Codex at the author's
direction. The builds, the axiom audit, the kernel replay and the external check are deterministic and do
not depend on those systems.

## License

Apache-2.0; see `LICENSE`. For `ArithmeticTopology/Vendor/Harfe` see the MIT license in that directory.
