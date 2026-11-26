import ArithmeticTopology.ExactMainClassification
import ArithmeticTopology.ActualRegularity
import ArithmeticTopology.WholePlaneGeometry

/-!
# Main results, restated with self-contained definitions

This file is for a mathematician checking that the formal statements say what
the paper says. It uses only Mathlib and the definitions below; nothing else
from the development needs to be read to understand the statements.

* `R h`, `Z h`, `C h` are the paper's `ℛ_h`, `𝒵_h = closure ℛ_h` and the
  planar core `𝒞_h = closure (ℛ_h ∖ ℝ)` (Section 1, (1.1)–(1.2)).
* `E h z` is the attractor of the collinear system `x ↦ d + z x`,
  `d ∈ {-h, -h+2, …, h}`, written in the contraction coordinate `z = 1/c`.
  For `n = h + 1` this is the paper's `E(c, n)`.

Each `*_eq` lemma is proved by `rfl`: the project's definitions are literally
these sets. Each theorem is a direct application of a project theorem, so its
axioms are those reported by `#print axioms` below.
-/

open Polynomial

namespace Review

/-- An integer polynomial has *height at most* `h` when all its coefficients
have absolute value at most `h`. -/
def HeightAtMost (h : ℤ) (p : ℤ[X]) : Prop := ∀ k : ℕ, |p.coeff k| ≤ h

/-- `ℛ_h`: complex roots of nonzero integer polynomials of height at most `h`.
(A nonzero polynomial with a root is nonconstant.) -/
def R (h : ℤ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p ≠ 0 ∧ HeightAtMost h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

/-- `𝒵_h`: the root closure. -/
def Z (h : ℤ) : Set ℂ := closure (R h)

/-- `𝒞_h`: the planar core, the closure of the non-real roots. -/
def C (h : ℤ) : Set ℂ := closure {z | z ∈ R h ∧ z.im ≠ 0}

theorem Z_eq (h : ℤ) : Z h = ArithmeticTopology.rootClosure h := rfl

theorem C_eq (h : ℤ) : C h = ArithmeticTopology.coreClosure h := rfl

/-- Attractor of `x ↦ d + z x`, `d ∈ {-h, -h+2, …, h}`: all sums
`∑ₖ dₖ zᵏ` with digits `dₖ = 2 iₖ - h`, `iₖ ∈ {0, …, h}`. -/
def E (h : ℕ) (z : ℂ) : Set ℂ :=
  Set.range fun i : ℕ → Fin (h + 1) => ∑' k : ℕ, ((2 * ((i k).val : ℤ) - h : ℤ) : ℂ) * z ^ k

theorem E_eq (h : ℕ) (z : ℂ) : E h z = ArithmeticTopology.ActualAttractor.attractor h z := rfl

/-- **Theorem 1.1, classification.** For every integer `h ≥ 1`, the planar core
`𝒞_h` is connected if and only if `h = q(q - 1)` for an integer `q ≥ 2`. -/
theorem main_theorem (h : ℕ) (hh : 1 ≤ h) :
    IsConnected (C h) ↔ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1) :=
  ArithmeticTopology.ReleaseGate.exact_main_classification h hh

/-- **Root–IFS dictionary.** Outside the closed unit disk, `c ∈ 𝒵_h` if and only
if the attractor `E(c, h + 1)` is connected. -/
theorem dictionary (h : ℕ) (hh : 1 ≤ h) {c : ℂ} (hc : 1 < ‖c‖) :
    c ∈ Z h ↔ IsConnected (E h c⁻¹) :=
  ArithmeticTopology.WholePlaneGeometry.exterior_rootClosure_iff_connected_attractor hh hc

/-- **Theorem 3.8, non-real regularity (root-closure form).** For every `h ≥ 1`,
every non-real point of `𝒵_h` outside the closed unit disk lies in the closure
of the interior of the core `𝒞_h`. -/
theorem nonreal_regularity (h : ℕ) (hh : 1 ≤ h) {c : ℂ} (hc : 1 < ‖c‖)
    (him : c.im ≠ 0) (hroot : c ∈ Z h) : c ∈ closure (interior (C h)) :=
  ArithmeticTopology.ActualRegularity.exterior_nonreal_regular hh hc him hroot

end Review

#print axioms Review.main_theorem
#print axioms Review.dictionary
#print axioms Review.nonreal_regularity
