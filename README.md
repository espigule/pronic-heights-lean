# Connectedness at pronic heights: formalization in Lean 4

Bernat Espigulé · Universitat de Girona · version 2.0.0, December 2026

[![build of modern/](https://github.com/espigule/pronic-heights-lean/actions/workflows/modern.yml/badge.svg)](https://github.com/espigule/pronic-heights-lean/actions/workflows/modern.yml)

Lean 4 formalization accompanying

> B. Espigulé, *The closure of the nonreal roots of bounded-height polynomials is
> connected exactly at pronic heights*, [arXiv:2611.14517](https://arxiv.org/abs/2611.14517).

The numbers of theorems, sections and figures below are those of the paper as of December 2026.

For an integer h ≥ 1, let ℛ_h be the set of complex roots of the nonzero integer
polynomials whose coefficients have absolute value at most h, let 𝒵_h be its
closure, and let 𝒞_h be the closure of its nonreal points. For h ≥ 5 the paper
proves a dichotomy: 𝒞_h is connected if h = q(q − 1) for an integer q, and
otherwise it has infinitely many connected components with nonempty interior.

![The set 𝒞_h near 5 at the heights 18 to 22](docs/near_integer.png)

*The set 𝒞_h near 5, on logarithmic scales (Figure 4 of the paper, a numerical illustration). At
height 20 = 5 · 4 the colours meet along the real axis and 𝒞_h is connected. Just below, white
channels cut the point 5 off; just above, infinitely many components accumulate at it.*

## What is proved

| Paper | Lean |
|---|---|
| **Theorem A** (connectedness), all clauses | proved |
| **Corollary 1.1** (dichotomy) | proved |
| **Theorem B** (infinitely many components on both sides of a pronic height) | proved |
| **Theorem C** (the three heights next to a square) | proved |
| **Theorem D** for h ≥ 5 (the real double zeros, and the real points of 𝒞_h) | proved |
| **Theorem E** (the heights 1, 3, 4 and 7: gaps between the real double zeros, next to the smallest one) | proved |
| **Corollary 1.2** (𝒟_h has finitely many components if and only if h is pronic, for every h ≥ 1) | proved |
| **Corollary 1.3** (Solomyak's diagonal trace has infinitely many components) | proved |
| **Section 2** (from polynomials to power series), all numbered statements | proved |
| **Section 3** (the pronic heights), all numbered statements | proved |
| **Section 4**: the separation criterion (Proposition 4.4) and what it gives on both sides of a pronic height and for small alphabets | proved |
| **Sections 5 to 7**: the heights 1, 3 and 4, the heights next to squares, the real double zeros | proved |

The table [`STATEMENTS.md`](STATEMENTS.md) names the Lean theorem for every numbered statement of the paper. One theorem
has no counterpart, Theorem 8.1, a step of the printed proof of Theorem E; Lean proves Theorem E by a simpler argument at
that place.

The proofs start from the definitions below and use no hypotheses and no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. In particular, they do not rely on the
results that the paper quotes from the literature in Section 2.

## The two parts

| directory | contents | Lean | to compile |
|---|---|---|---|
| `modern/` | the disconnected heights; Theorem E; Sections 2, 4, 6 and 7; the main results for h ≥ 5, with Proposition 3.2 as the only input for the pronic ones | 4.37.1, Mathlib v4.37.1 | 123 files, about ten minutes |
| `formal/` | Theorem A with its certificates; Proposition 3.2; all theorems without hypotheses | 4.19.0, Mathlib `c44e0c8` | 1,251 files, about eight hours of processor time |

**To read the formalization, start in `modern/`.** The file `Pronic/Statements.lean` has the
definitions and the statements, `Pronic/MainResults.lean` proves the main results for h ≥ 5, and
`Gaps/Results.lean` proves Theorem E and its corollaries. What they say about the heights that
are not pronic has no hypotheses. What they say about the pronic heights h ≥ 6 is derived from
one statement, Proposition 3.2 of the paper: at height q(q − 1), q ≥ 3, every point of (1/q, 1)
is a double zero of an admissible series.

`formal/` proves this statement, by several hundred files of exact certificates, together
with the rest of Theorem A. It contains the same files `Pronic/*.lean` and `Gaps/*.lean` as
`modern/`, and the file `formal/Review/PronicHeights.lean` joins the parts and proves all the
theorems:

```lean
theorem theorem_A : Spec.TheoremA
theorem corollary_1_1 : Spec.CorollaryDichotomy
theorem theorem_B : Spec.TheoremB
theorem theorem_C : Spec.TheoremC
theorem theorem_D_i {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.RealTracesSplit h
theorem theorem_D_i_active {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.ActiveTracesSplit h
theorem realPoints {h : ℕ} (h5 : 5 ≤ h) :
    (∀ q : ℕ, 2 ≤ q → h = q * (q - 1) → Spec.D h = Ico (q : ℝ)⁻¹ 1 ∧ Spec.A h = Ico (q : ℝ)⁻¹ 1) ∧
      (¬ Spec.IsPronic h → Spec.InfinitelyManyComponentsR (Spec.D h) ∧
        Spec.InfinitelyManyComponentsR (Spec.A h))
theorem theorem_E : Spec.TheoremE
theorem theorem_D_all : Spec.TheoremD
theorem corollary_1_2 : Spec.CorollaryRealDichotomy
theorem corollary_1_3 : Spec.CorollarySolomyak
```

The results of Sections 2 to 5 follow in the same file.

## The definitions

```lean
def HeightAtMost (h : ℕ) (p : ℤ[X]) : Prop := ∀ k : ℕ, |p.coeff k| ≤ (h : ℤ)

def R (h : ℕ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p ≠ 0 ∧ HeightAtMost h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

def Z (h : ℕ) : Set ℂ := closure (R h)

def C (h : ℕ) : Set ℂ := closure {z | z ∈ R h ∧ z.im ≠ 0}

def IsPronic (h : ℕ) : Prop := ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)

def IsComponent (S K : Set ℂ) : Prop := ∃ z ∈ S, K = connectedComponentIn S z
```

For example, Corollary 1.1 is the statement

```lean
def CorollaryDichotomy : Prop := ∀ h : ℕ, 5 ≤ h →
  (IsPronic h → IsConnected (C h)) ∧
  (¬ IsPronic h → {K | IsComponent (C h) K ∧ (interior K).Nonempty}.Infinite)
```

Theorem E consists of `RealTracesSplit h` (each of the sets 𝒟_h, (0,1) ∖ 𝒟_h and Δ_h has infinitely
many components) and of a statement on the position of the gaps, with ε = 10⁻⁸⁷:

```lean
def GapsNearMin (h : ℕ) (ε : ℝ) : Prop :=
  ∃ v w : ℝ, IsLeast (D h) v ∧ w ∈ A h ∧ |w - v| < ε ∧ ∀ δ > 0,
    {x | x ∈ D h ∧ x ∈ Delta h ∧ |x - w| < δ ∧
      ∃ y, 0 < y ∧ y < x ∧ Disjoint (Ioo y x) (D h)}.Infinite
```

## Build

```
cd modern && lake exe cache get && lake build && lake env lean scripts/Axioms.lean
cd formal && lake exe cache get && lake build Pronic Gaps PronicHeights && lake env lean scripts/AxiomAudit.lean
```

The workflow `.github/workflows/modern.yml` does the first on every push. The second is the
workflow `formal.yml`, which is started by hand and takes three to four and a half hours.

## Status of the checks

| what | result | report |
|---|---|---|
| `modern/`: build from scratch | no errors and no warnings; no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern` | `modern/reports/build.txt` |
| `modern/`: axiom audit | all 4,446 declarations (3,523 theorems): only the three standard axioms | `modern/reports/axioms.txt` |
| `modern/`: kernel replay | `leanchecker` accepts every module | `modern/reports/leanchecker.txt` |
| `modern/`: external checker | nanoda 0.4.31 accepts the main results with everything on which they depend, 56,554 declarations | `modern/reports/nanoda.txt` |
| `formal/`: Theorem A | two complete builds of the 1,191 modules, on Linux (1 October 2026) and on macOS (21 October 2026); axiom audit; kernel replay with lean4checker | `reports/theorem_A_2026-10.md` |
| `formal/`: Theorems A to D without hypotheses | two complete builds on GitHub's machines from the sources alone, on [25 December](https://github.com/espigule/pronic-heights-lean/actions/runs/51775337326) and [26 December 2026](https://github.com/espigule/pronic-heights-lean/actions/runs/51840941043), and one on top of the compiled files of October: no errors and no warnings; axiom audit; source scan; kernel replay with lean4checker | `reports/pronic_heights_2026-12-25.md` |
| `formal/`: all theorems, with Theorem E and the results of Sections 2 to 5 | `Pronic` and `Gaps` compile without errors and warnings; the complete build from the sources alone was started on GitHub's machines on 26 December 2026 ([run](https://github.com/espigule/pronic-heights-lean/actions/runs/51974118517)) and takes three to four and a half hours | `reports/pronic_heights_2026-12-26.md` |

## Contents

| path | contents |
|---|---|
| `modern/` | a Lake project with its own `README.md` |
| `formal/` | a Lake project with its own `README.md`; the complete sources of Theorem A |
| `formal/Review/PronicHeights.lean` | all theorems without hypotheses |
| `formal/Review/ShortVersion.lean`, `formal/Review/MainTheorem.lean` | the headline statements of the development of Theorem A, with self-contained definitions |
| `STATEMENTS.md` | the Lean theorem for every numbered statement of the paper |
| `reports/` | the checks of the development of Theorem A, October 2026, of Theorems A to D without hypotheses, 25 December 2026, and of the present files, 26 December 2026 |
| `docs/` | the picture above |
| `checks/` | three exact Python programs for Section 6 of the paper; Lean proves the same facts in `modern/` without them |

## Scope

- **What Lean checks.** Lean verifies the formal statements, not the printed
  arguments. Whether a formal statement says what the paper says is settled by reading
  it. The definitions use Mathlib only, so the statements can be compared with the paper
  without opening the proofs.
- **`modern/`** follows the printed proofs of Sections 4, 6 and 7.1 and of Proposition 2.5, and for
  Theorem E those of Section 8, with a simpler analysis of the digits at a tip.
  Sixty-six of its files are taken from `formal/` and adapted to the current Mathlib.
- **The finite checks for Theorem E.** The digits, constants and case distinctions in
  `Gaps/Height*.lean` were found by programs outside of Lean. Lean does not rely on those
  programs: its kernel evaluates the checks in exact arithmetic with natural numbers.
- **`formal/ArithmeticTopology`** was written in September and October 2026. Several of its
  proofs take a different route from the printed ones, and the comments in its files use the
  title and the labels of an earlier manuscript.

## Use of AI systems

The development of Theorem A was written with the assistance of AI systems (OpenAI
ChatGPT and Codex) at the author's direction, and Anthropic Claude assisted with
assembling and checking its verification archive. The files `Pronic/*.lean` and
`Gaps/*.lean`, the adaptation of 66 files to the current Mathlib, and
`Review/PronicHeights.lean` were written by
Anthropic Claude (Claude Opus 5.5 and 5.6) at the author's direction. The builds, the axiom
audits, the kernel replays and the external check are deterministic and do not depend on
those systems.

## License and citation

Apache-2.0; see `LICENSE`. The three files in `ArithmeticTopology/Vendor/Harfe` (the
cubical Sperner lemma and Brouwer's fixed point theorem for the cube) are adapted from
[harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4),
under the MIT license in that directory. Citation metadata: `CITATION.cff`.
