# The numbered statements of the paper in Lean

This table says for every theorem, proposition, corollary and lemma of the paper which theorem in Lean corresponds to
it. The numbers are those of the paper as of December 2026.

- The files `Pronic/*.lean` and `Gaps/*.lean` are the same in `modern/` and in `formal/`. `Review/*.lean` is only in
  `formal/`. Names that begin with `PronicHeights` are in `Review/PronicHeights.lean`.
- All these theorems are proved without hypotheses. They use no axioms beyond `propext`, `Classical.choice` and
  `Quot.sound`.
- The definitions are in `Pronic/Statements.lean`. The coefficient of `z^(k+1)` in a series is written `a k`.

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
| Lemma 4.2 (comparison) | (i) `Pronic.Cascade.Ref.unique`, (ii) `Ref.exists_radius` and `Radius.separation` | for a positive lower bound `m`; this is no restriction, by Lemma 2.6 |
| Lemma 4.3 (open and closed root sets) | `Pronic.Cascade.Radius.clopen_pair`, `Pronic.SmallParts₂.nested`; real points: `LiveAt.real_pieces` | in the form that the proofs use |
| Proposition 4.4 (separation criterion) | `Pronic.proposition_4_4` | in a more general form: for a range of heights, with components that are nested as the height increases |
| Proposition 4.5 (above a pronic height) | `PronicHeights.corollary_4_5` | called Corollary 4.5 in the comments of the Lean files |
| Proposition 4.6 (below a pronic height) | `Pronic.theorem_4_6` | called Theorem 4.6 in the comments of the Lean files |
| Corollary 4.7 (smaller sets of coefficients) | `Pronic.corollary_4_7` | in a slightly stronger form: the components can be chosen so that they grow with the set of coefficients |

## Section 5: the heights 1, 3 and 4

| paper | Lean | remarks |
|---|---|---|
| Proposition 5.1 (planar separation) | `PronicHeights.proposition_5_1` | |
| Lemma 5.2 (reciprocal gluing) | `PronicHeights.lemma_5_2` | |

## Section 6: the square-adjacent heights

| paper | Lean | remarks |
|---|---|---|
| Lemma 6.2 (anchors) | `Pronic.Live.Hyp.phi_low`, `Hyp.phi_high` | for q ≥ 8 |
| Lemma 6.3, Lemma 6.4 | inside `Pronic.Cascade.square_anchor_large`, `explicit` and `branch_anchor` | the three inequalities are checked there |
| Lemma 6.5 (maxima along the tree), with its variant in Appendix E | `Pronic.Live.Reach.exists_maxAt`, `Reach.child_viable`, `child_max_bounds`, `child_diff`; `Pronic.Cascade.child_max`, `child_shift` | for q ≥ 8, and for the heights 9 and 25 |
| Lemma 6.6 (from branching prefixes to a live witness), with its variant in Appendix E | `Pronic.Live.exists_anchor`, `level_live`; `Pronic.Cascade.branch_anchor` | for q ≥ 8, and for the heights 9 and 25 |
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
| (8.2), the recursion for weights and moments | `Pronic.Gaps.W_step`, `M_step` | |
| Lemma 8.1 (position) | `Pronic.Gaps.Frame.position` | |
| Lemma 8.2 (realization) | `Pronic.Gaps.Frame.realize` | |
| Definition 8.3 (tips) | `Pronic.Gaps.Data.Tip` | |
| Proposition 8.4 (finite checks) | `Pronic.Gaps.Height1.checks`, `Height3.checks`, `Height4.checks`, `Height7.checks` | (b), (c) and (d) are the fields `cost`, `sep` and `land` of `Pronic.Gaps.Data`; see the note below |
| Lemma 8.5 (tails are tame) | `Pronic.Gaps.Data.tail_of_min` | |
| Proposition 8.6 (moves) | `Pronic.Gaps.Data.Tip.move` | |

The formal proof of Theorem E uses longer initial words than the paper (518, 289, 258 and 178 digits instead of 241, 121, 104
and 78) and, at the heights 3 and 7, more patterns. This is why it places the gaps within 10⁻⁸⁷ of the smallest double zero, and the
paper within 10⁻⁴⁰.

## The appendices

Lemma F.1, the main step in the proof of Proposition 2.4, is `ArithmeticTopology.ActualRegularity.exterior_nonreal_regular`.
Appendices A to D contain steps of the proofs of Proposition 3.2 and Proposition 5.1, and finite checks. Lean proves these
results by its own steps and checks, so there is no table for them. Appendix E proves Propositions 6.8 and 6.9, which are in the
table of Section 6.
