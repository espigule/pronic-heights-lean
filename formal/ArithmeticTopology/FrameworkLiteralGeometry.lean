import ArithmeticTopology.ConjugatePairBound

noncomputable section
open Polynomial

namespace ArithmeticTopology.FrameworkLiteralGeometry

/-- Literal reciprocal-norm form of the constant-one conjugate-pair bound. -/
theorem reciprocal_fourth_bound (p : ℝ[X]) {A : ℝ} {z : ℂ}
    (hp : p.coeff 0 = 1) (hA : 0 ≤ A)
    (hcoeff : ∀ n, 0 < n → |p.coeff n| ≤ A)
    (hz : Polynomial.aeval z p = 0) (him : z.im ≠ 0) :
    ‖z‖⁻¹ ^ 4 ≤ 4 * (1 + A ^ 2) := by
  have hz0 : z ≠ 0 := by intro h; exact him (by simp [h])
  have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hb := ConjugatePairBound.normalized_polynomial_two_zero_bound p hp hA hcoeff hz him
  rw [inv_pow, ← one_div]
  exact (div_le_iff₀ (pow_pos hnpos 4)).mpr hb

/-- The real-coefficient version of the annulus exclusion, with an arbitrary
real leading-coefficient lower bound at least two. -/
theorem reciprocal_norm_lt_sqrt (p : ℝ[X]) {A h k : ℝ} {z : ℂ}
    (hp : p.coeff 0 = 1) (hA : 0 ≤ A)
    (hcoeff : ∀ n, 0 < n → |p.coeff n| ≤ A)
    (hz : Polynomial.aeval z p = 0) (him : z.im ≠ 0)
    (hh : 2 ≤ h) (hk : 2 ≤ k) (hAk : A ≤ h / k) :
    ‖z‖⁻¹ < Real.sqrt (h + 1) := by
  have hkp : 0 < k := by linarith
  have hmul : A * k ≤ h := (le_div_iff₀ hkp).mp hAk
  have hAhalf : 2 * A ≤ h := by nlinarith [mul_nonneg hA (sub_nonneg.mpr hk)]
  have hsq : 4 * A ^ 2 ≤ h ^ 2 := by
    have he := (sq_le_sq₀ (by positivity : 0 ≤ 2 * A) (by linarith : 0 ≤ h)).mpr hAhalf
    nlinarith
  have hb := reciprocal_fourth_bound p hp hA hcoeff hz him
  have hstrict : ‖z‖⁻¹ ^ 4 < (h + 1) ^ 2 := by nlinarith
  have hnonneg : 0 ≤ ‖z‖⁻¹ := by positivity
  have hsqrt := Real.sq_sqrt (show 0 ≤ h + 1 by linarith)
  apply lt_of_not_ge
  intro hnot
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hnonneg).mpr hnot
  have hs2 := (sq_le_sq₀ (show 0 ≤ h + 1 by linarith) (sq_nonneg (‖z‖⁻¹))).mpr
    (show h + 1 ≤ (‖z‖⁻¹) ^ 2 by nlinarith)
  nlinarith

end ArithmeticTopology.FrameworkLiteralGeometry

#print axioms ArithmeticTopology.FrameworkLiteralGeometry.reciprocal_fourth_bound
#print axioms ArithmeticTopology.FrameworkLiteralGeometry.reciprocal_norm_lt_sqrt
