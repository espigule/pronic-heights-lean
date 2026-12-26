# The numbered statements of the paper in Lean

This table says for every theorem, proposition, corollary and lemma of the paper which theorem in Lean corresponds to
it. The numbers are those of the paper as of December 2026.

- The files `Pronic/*.lean` and `Gaps/*.lean` are the same in `modern/` and in `formal/`. `Review/*.lean` is only in
  `formal/`. Names that begin with `PronicHeights` are in `Review/PronicHeights.lean`.
- All these theorems are proved without hypotheses. They use no axioms beyond `propext`, `Classical.choice` and
  `Quot.sound`.
- The definitions are in `Pronic/Statements.lean`. The coefficient of `z^(k+1)` in a series is written `a k`.

The only numbered theorem without a counterpart is Theorem 8.1. It is a step of the printed proof of Theorem E, and Lean
proves Theorem E by a simpler argument at that place.

## Introduction

| paper | Lean | remarks |
|---|---|---|
| Theorem A (connectedness) | `PronicHeights.theorem_A` | |
| number of connected cores up to a height, after Theorem A | `ShortVersion.count` | in `Review/ShortVersion.lean` |
| Corollary 1.1 (dichotomy) | `PronicHeights.corollary_1_1` | |
| (1.4), the one-line computation | `Pronic.one_line` | |
| Theorem B (infinitely many components) | `PronicHeights.theorem_B` | |
| Theorem C (square-adjacent heights) | `PronicHeights.theorem_C` | |
| Theorem D (real double zeros) | `PronicHeights.theorem_D_i`, `theorem_D_i_active`, `realPoints` | |
| Theorem E (the heights 1, 3, 4 and 7) | `PronicHeights.theorem_E` | |
| Corollary 1.2 | `PronicHeights.corollary_1_2` | the conjecture of Shmerkin and Solomyak is the case h = 1 |
| Corollary 1.3 (Solomyak's diagonal trace) | `PronicHeights.corollary_1_3` | |

## Section 2: from polynomials to power series

| paper | Lean | remarks |
|---|---|---|
| (2.1), two known properties | `PronicHeights.known_properties` | quoted in the paper, proved in Lean |
| Proposition 2.1 | `Pronic.proposition_2_1` | |
| Lemma 2.2 (conjugate-pair bound) | `Pronic.lemma_2_2` | |
| Proposition 2.3 | `Pronic.proposition_2_3` | |
| Proposition 2.4 (density of interior) | `Pronic.proposition_2_4` | |
| Proposition 2.5 (Peano structure) | `Pronic.proposition_2_5` | the proof in `Pronic/Peano.lean` is the printed one |
| Lemma 2.6 | `Pronic.lemma_2_6` | |
| Lemma 2.7 (inactive double zeros) | `Pronic.lemma_2_7` | the proof that they are isolated differs from the printed one |

## Section 3: the connected heights

| paper | Lean | remarks |
|---|---|---|
| Lemma 3.1 (pronic double-zero bound) | `Pronic.pronic_double_zero_bound` | |
| Proposition 3.2 (pronic continuation) | `PronicHeights.pronicContinuation`, `PronicHeights.height_two` | stated with double zeros instead of bounded orbits |
| Proposition 3.3 (connected pronic cores) | `PronicHeights.proposition_3_3` | |
| Proposition 3.4 (endpoint activation) | `PronicHeights.proposition_3_4` | |

## Section 4: separating components near a double zero

| paper | Lean | remarks |
|---|---|---|
| Lemma 4.1 | `Pronic.Cascade.Radius.cover`, `Radius.isClosed_zeros`, `Ref.exists_nonreal_cut` | in the form that the proofs use; the constant coefficient of a series may be any positive integer |
| Lemma 4.2 (comparison) | (i) `Pronic.Cascade.Ref.unique`, (ii) `Ref.exists_radius` and `Radius.separation` | for a positive lowest digit; this is no restriction, by Lemma 2.6 |
| Lemma 4.3 (clopen root sets) | `Pronic.Cascade.Radius.clopen_pair`, `Pronic.SmallParts₂.nested`; real points: `LiveAt.real_pieces` | in the form that the proofs use |
| Proposition 4.4 (separation criterion) | `Pronic.proposition_4_4` | |
| Corollary 4.5 (above a pronic height) | `PronicHeights.corollary_4_5` | |
| Theorem 4.6 (below a pronic height) | `Pronic.theorem_4_6` | |
| Corollary 4.7 (alphabets) | `Pronic.corollary_4_7` | |

## Section 5: the heights 1, 3 and 4

| paper | Lean | remarks |
|---|---|---|
| Proposition 5.1 (residual planar separation) | `PronicHeights.proposition_5_1` | |
| Lemma 5.2 (reciprocal gluing) | `PronicHeights.lemma_5_2` | |

## Section 6: the square-adjacent heights

| paper | Lean | remarks |
|---|---|---|
| Lemma 6.2 (anchors) | `Pronic.Live.Hyp.phi_low`, `Hyp.phi_high` | for q ≥ 8 |
| Lemma 6.3, Lemma 6.4 | inside `Pronic.Cascade.square_anchor_large`, `explicit` and `branch_anchor` | the three inequalities are checked there |
| Lemma 6.5 (maxima along the tree) | `Pronic.Live.Reach.exists_maxAt`, `Reach.child_viable`, `child_max_bounds`, `child_diff`; `Pronic.Cascade.child_max`, `child_shift` | for q ≥ 8, and for the heights 9 and 25 |
| Lemma 6.6 (from branching prefixes to a live witness) | `Pronic.Live.exists_anchor`, `level_live`; `Pronic.Cascade.branch_anchor` | for q ≥ 8, and for the heights 9 and 25 |
| Proposition 6.7 (q ≥ 8) | `Pronic.Live.exists_live_witness` | |
| Proposition 6.8 (explicit witnesses) | `Pronic.Cascade.height_7`, `height_8`, `height_14`, …, `height_49` | the series are the arguments of `explicit` |
| Proposition 6.9 (heights 9 and 25) | `Pronic.Cascade.height_9`, `height_25` | |
| Propositions 6.7 to 6.9 together | `Pronic.exists_live_square_adjacent` | with the definition of a live series of Section 4.3 |

## Section 7: real double zeros

| paper | Lean | remarks |
|---|---|---|
| Lemma 7.1 (completion) | `Pronic.Cascade.Ref.exists_double` | |
| Proposition 7.2 | `Pronic.proposition_7_2` | |

## Section 8: gaps next to the smallest double zero

| paper | Lean | remarks |
|---|---|---|
| Theorem 8.1 (structure at a relative tip) | none | `Gaps/Tip.lean` and `Gaps/Move.lean` take its place in the proof of Theorem E |

## Appendix A

| paper | Lean | remarks |
|---|---|---|
| Lemma A.1 | `ArithmeticTopology.ActualRegularity.exterior_nonreal_regular` | |

## The supplement

Sections S1 to S5 of the supplement contain steps of the proofs of Proposition 3.2, Proposition 5.1 and Theorem E, and
the finite checks that they use. Lean proves these results by its own steps and checks, so there is no table for them.
