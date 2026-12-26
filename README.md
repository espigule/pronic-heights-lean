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
| **Theorem E** (the real double zeros next to the smallest one, at the heights 1, 3, 4 and 7), and with it Corollary 1.2 at the heights 1, 3 and 4 and Corollary 1.3 | not formalized |
| Proposition 2.3 (the real points of 𝒵_h, the annulus in the interior of 𝒞_h, connectedness of 𝒵_h ∖ {0}) and Proposition 2.4 (density of the interior) | proved |
| Lemma 3.1, Propositions 3.2 and 3.3 (the pronic heights) | proved |

The proofs start from the definitions below and use no hypotheses and no axioms beyond
`propext`, `Classical.choice` and `Quot.sound`. In particular, they do not rely on the
results that the paper quotes from the literature in Section 2.

## The two parts

| directory | contents | Lean | to compile |
|---|---|---|---|
| `modern/` | the disconnected heights; the main results for h ≥ 5, with Proposition 3.2 as the only input for the pronic ones | 4.37.1, Mathlib v4.37.1 | 85 files, a few minutes |
| `formal/` | Theorem A with its certificates; Proposition 3.2; Theorems A to D without hypotheses | 4.19.0, Mathlib `c44e0c8` | 1,213 files, about eight hours of processor time |

**To read the formalization, start in `modern/`.** The file `Pronic/Statements.lean` has the
definitions and the statements, and `Pronic/MainResults.lean` proves the main results. What
it says about the heights that are not pronic has no hypotheses. What it says about the
pronic heights h ≥ 6 is derived from one statement, Proposition 3.2 of the paper: at height
q(q − 1), q ≥ 3, every point of (1/q, 1) is a double zero of an admissible series.

`formal/` proves this statement, by several hundred files of exact certificates, together
with the rest of Theorem A. It contains the same 19 files `Pronic/*.lean` as `modern/`, and
the file `formal/Review/PronicHeights.lean` joins the two parts and proves Theorems A to D:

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
```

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

## Build

```
cd modern && lake exe cache get && lake build && lake env lean scripts/Axioms.lean
cd formal && lake exe cache get && lake build Pronic PronicHeights && lake env lean scripts/AxiomAudit.lean
```

The workflow `.github/workflows/modern.yml` does the first on every push. The second is the
workflow `formal.yml`, which is started by hand and takes three to four and a half hours.

## Status of the checks

| what | result | report |
|---|---|---|
| `modern/`: build from scratch | no errors and no warnings; no `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern` | `modern/reports/build.txt` |
| `modern/`: axiom audit | all 2,199 declarations (1,824 theorems): only the three standard axioms | `modern/reports/axioms.txt` |
| `modern/`: kernel replay | `leanchecker` accepts every module | `modern/reports/leanchecker.txt` |
| `modern/`: external checker | nanoda 0.4.31 accepts the main results with everything on which they depend, 54,426 declarations | `modern/reports/nanoda.txt` |
| `formal/`: Theorem A | two complete builds of the 1,191 modules, on Linux (1 October 2026) and on macOS (21 October 2026); axiom audit; kernel replay with lean4checker | `reports/theorem_A_2026-10.md` |
| `formal/`: Theorems A to D without hypotheses | `lake build PronicHeights`, on top of the compiled files of October: no errors and no warnings. The nine theorems of `Review/PronicHeights.lean` depend only on the three standard axioms, and so do all 49,492 declarations (39,204 theorems) of the 851 modules behind them. lean4checker accepts the new modules | `reports/pronic_heights_2026-12-25.md` |
| `formal/`: the same, from the sources alone | [complete build on GitHub's machines](https://github.com/espigule/pronic-heights-lean/actions/runs/51840941043) of the present Lean files, finished on 26 December 2026: no errors and no warnings; the axiom audit and the source scan pass. An [earlier one](https://github.com/espigule/pronic-heights-lean/actions/runs/51775337326) passed on 25 December | `reports/pronic_heights_2026-12-25.md` |

## Contents

| path | contents |
|---|---|
| `modern/` | a Lake project with its own `README.md` |
| `formal/` | a Lake project with its own `README.md`; the complete sources of Theorem A |
| `formal/Review/PronicHeights.lean` | Theorems A to D without hypotheses |
| `formal/Review/ShortVersion.lean`, `formal/Review/MainTheorem.lean` | the headline statements of the development of Theorem A, with self-contained definitions |
| `reports/` | the checks of the development of Theorem A, October 2026, and of Theorems A to D without hypotheses, 25 December 2026 |
| `docs/` | the picture above |
| `checks/` | three exact Python programs for Section 6 of the paper; Lean proves the same facts in `modern/` without them |

## Scope

- **What Lean checks.** Lean verifies the formal statements, not the printed
  arguments. Whether a formal statement says what the paper says is settled by reading
  it. The definitions use Mathlib only, so the statements can be compared with the paper
  without opening the proofs.
- **`modern/`** follows the printed proofs of Sections 4, 6 and 7.1 of the paper.
  Sixty-six of its files are taken from `formal/` and adapted to the current Mathlib.
- **`formal/ArithmeticTopology`** was written in September and October 2026. Several of its
  proofs take a different route from the printed ones, and the comments in its files use the
  title and the labels of an earlier manuscript.

## Use of AI systems

The development of Theorem A was written with the assistance of AI systems (OpenAI
ChatGPT and Codex) at the author's direction, and Anthropic Claude assisted with
assembling and checking its verification archive. The files `Pronic/*.lean`, the adaptation
of 66 files to the current Mathlib, and `Review/PronicHeights.lean` were written by
Anthropic Claude (Claude Opus 5.5 and 5.6) at the author's direction. The builds, the axiom
audits, the kernel replays and the external check are deterministic and do not depend on
those systems.

## License and citation

Apache-2.0; see `LICENSE`. The three files in `ArithmeticTopology/Vendor/Harfe` (the
cubical Sperner lemma and Brouwer's fixed point theorem for the cube) are adapted from
[harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4),
under the MIT license in that directory. Citation metadata: `CITATION.cff`.
