import ArithmeticTopology.ReciprocalRoots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
A finite-polynomial conjugate-pair bound, using coefficient energy.
Reversing a quadratic factor preserves its product's coefficient energy.
This algebraic identity replaces the Blaschke-factor/Parseval argument.
-/

noncomputable section
open Polynomial Finset

namespace ArithmeticTopology.ConjugatePairBound

private def dot (p q : ℝ[X]) : ℝ := p.sum (fun n a => a * q.coeff n)

private theorem dot_add_left (p q r : ℝ[X]) :
    dot (p + q) r = dot p r + dot q r := by
  exact Polynomial.sum_add_index p q _ (by simp) (by intros; ring)

private theorem dot_add_right (p q r : ℝ[X]) :
    dot p (q + r) = dot p q + dot p r := by
  simp [dot, Polynomial.sum_def, mul_add, Finset.sum_add_distrib]

private theorem dot_monomial (n : ℕ) (a : ℝ) (q : ℝ[X]) :
    dot (monomial n a) q = a * q.coeff n := by
  simp [dot]

private theorem dot_symm (p q : ℝ[X]) : dot p q = dot q p := by
  unfold dot
  rw [Polynomial.sum_eq_of_subset _ (by simp) (Finset.subset_union_left :
      p.support ⊆ p.support ∪ q.support),
    Polynomial.sum_eq_of_subset _ (by simp) (Finset.subset_union_right :
      q.support ⊆ p.support ∪ q.support)]
  exact Finset.sum_congr rfl (by intros; ring)

private theorem dot_C_mul_left (a : ℝ) (p q : ℝ[X]) :
    dot (C a * p) q = a * dot p q := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [mul_add, dot_add_left, hp, hr]
  | monomial n b => simp [C_mul_monomial, dot_monomial, mul_assoc]

private theorem dot_C_mul_right (a : ℝ) (p q : ℝ[X]) :
    dot p (C a * q) = a * dot p q := by
  rw [dot_symm, dot_C_mul_left, dot_symm q p]

private theorem dot_X_mul (p q : ℝ[X]) :
    dot (X * p) (X * q) = dot p q := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [mul_add, dot_add_left, hp, hr]
  | monomial n a => simp [X_mul_monomial, dot_monomial, coeff_X_mul]

/-- Sum of squares of the real coefficients. -/
def energy (p : ℝ[X]) : ℝ := dot p p

/-- Reversing a quadratic factor preserves coefficient energy. -/
theorem energy_reverse_quadratic (a b c : ℝ) (q : ℝ[X]) :
    energy ((C a * X ^ 2 + C b * X + C c) * q) =
      energy ((C c * X ^ 2 + C b * X + C a) * q) := by
  have h : ∀ d e f : ℝ,
      (C d * X ^ 2 + C e * X + C f) * q =
      C d * (X * (X * q)) + C e * (X * q) + C f * q := by
    intros; ring
  simp only [h, energy, dot_add_left, dot_add_right, dot_C_mul_left,
    dot_C_mul_right, dot_X_mul]
  rw [dot_symm q (X * (X * q)), dot_symm q (X * q)]
  ring

/-- Each coefficient square is bounded by coefficient energy. -/
theorem coeff_sq_le_energy (p : ℝ[X]) (n : ℕ) : p.coeff n ^ 2 ≤ energy p := by
  unfold energy dot
  rw [Polynomial.sum_eq_of_subset _ (by simp)
    (Finset.subset_union_left : p.support ⊆ p.support ∪ {n})]
  simpa [pow_two] using Finset.single_le_sum
    (fun i (_ : i ∈ p.support ∪ {n}) => mul_self_nonneg (p.coeff i))
    (Finset.mem_union_right p.support (Finset.mem_singleton_self n))

/-- A non-real conjugate pair forces a lower coefficient-energy bound. -/
theorem conjugate_pair_energy (p : ℝ[X]) {z : ℂ}
    (hz : Polynomial.aeval z p = 0) (him : z.im ≠ 0) :
    p.coeff 0 ^ 2 ≤ ‖z‖ ^ 4 * energy p := by
  obtain ⟨q, hp⟩ := p.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him
  have hform : X ^ 2 - C (2 * z.re) * X + C (‖z‖ ^ 2) =
      C (1 : ℝ) * X ^ 2 + C (-(2 * z.re)) * X + C (‖z‖ ^ 2) := by
    simp; ring
  have he := energy_reverse_quadratic 1 (-(2 * z.re)) (‖z‖ ^ 2) q
  have hlow := coeff_sq_le_energy
    ((C (‖z‖ ^ 2) * X ^ 2 + C (-(2 * z.re)) * X + C 1) * q) 0
  rw [hp, hform]
  rw [he]
  simp [mul_coeff_zero, pow_two] at hlow ⊢
  nlinarith [mul_nonneg (sq_nonneg (‖z‖ ^ 2)) (sub_nonneg.mpr hlow)]

/-- Coefficient energy after scaling by a radius whose square is one half. -/
theorem scaled_energy_le (p : ℝ[X]) {A R : ℝ}
    (hA : 0 ≤ A) (hcoeff : ∀ n, 0 < n → |p.coeff n| ≤ A)
    (hR : R ^ 2 = 1 / 2) : energy (p.comp (C R * X)) ≤ p.coeff 0 ^ 2 + A ^ 2 := by
  let N := (p.comp (C R * X)).natDegree
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1)) =
      1 - (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hterm (k : ℕ) :
      (p.coeff (k + 1) * R ^ (k + 1)) ^ 2 ≤ A ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    have hb : p.coeff (k + 1) ^ 2 ≤ A ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (p.coeff (k + 1))) hA).mpr
        (hcoeff (k + 1) (by omega))
    have hpow : (R ^ (k + 1)) ^ 2 = (1 / 2 : ℝ) ^ (k + 1) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hR]
    rw [mul_pow, hpow]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  unfold energy dot
  rw [Polynomial.sum_over_range _ (by simp)]
  change (∑ i ∈ Finset.range (N + 1),
    (p.comp (C R * X)).coeff i * (p.comp (C R * X)).coeff i) ≤ _
  simp only [Polynomial.comp_C_mul_X_coeff]
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range N) => hterm k)
  rw [← Finset.mul_sum, hgeom] at hs
  simp only [pow_two] at hs
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N, sq_nonneg A]

/-- Every non-real zero of a bounded-coefficient real polynomial satisfies
the conjugate-pair bound. No disk restriction is needed for finite polynomials. -/
theorem polynomial_two_zero_bound (p : ℝ[X]) {A : ℝ} {z : ℂ}
    (hA : 0 ≤ A)
    (hcoeff : ∀ n, 0 < n → |p.coeff n| ≤ A)
    (hz : Polynomial.aeval z p = 0) (him : z.im ≠ 0) :
    p.coeff 0 ^ 2 ≤ 4 * (p.coeff 0 ^ 2 + A ^ 2) * ‖z‖ ^ 4 := by
  let R : ℝ := Real.sqrt (1 / 2)
  have hRpos : 0 < R := Real.sqrt_pos.2 (by norm_num)
  have hR : R ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hR0 : R ≠ 0 := ne_of_gt hRpos
  have hRc0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR0
  have hroot : Polynomial.aeval (z / (R : ℂ)) (p.comp (C R * X)) = 0 := by
    rw [Polynomial.aeval_comp]
    simpa [hRc0, mul_div_cancel₀] using hz
  have him' : (z / (R : ℂ)).im ≠ 0 := by
    simp only [Complex.div_ofReal_im]
    exact div_ne_zero him hR0
  have he := conjugate_pair_energy (p.comp (C R * X)) hroot him'
  have hb := scaled_energy_le p hA hcoeff hR
  have hnorm : ‖z / (R : ℂ)‖ ^ 4 = 4 * ‖z‖ ^ 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos, div_pow]
    have hR4 : R ^ 4 = 1 / 4 := by
      calc
        R ^ 4 = (R ^ 2) ^ 2 := by ring
        _ = 1 / 4 := by rw [hR]; norm_num
    rw [hR4]
    ring
  simp only [Polynomial.comp_C_mul_X_coeff, pow_zero, mul_one] at he
  rw [hnorm] at he
  have hmul := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * ‖z‖ ^ 4)
  nlinarith

/-- The constant-one specialization of the finite-polynomial two-zero bound. -/
theorem normalized_polynomial_two_zero_bound (p : ℝ[X]) {A : ℝ} {z : ℂ}
    (hp : p.coeff 0 = 1) (hA : 0 ≤ A)
    (hcoeff : ∀ n, 0 < n → |p.coeff n| ≤ A)
    (hz : Polynomial.aeval z p = 0) (him : z.im ≠ 0) :
    1 ≤ 4 * (1 + A ^ 2) * ‖z‖ ^ 4 := by
  simpa [hp] using polynomial_two_zero_bound p hA hcoeff hz him

/-- Actual bounded-height integer polynomials with leading coefficient of
absolute value at least two have all non-real roots strictly inside the
radius sqrt(h+1). This supplies the finite-polynomial analytic input to the
exterior monic reduction. -/
theorem integer_nonmonic_root_norm_sq_lt {h : ℤ} {p : ℤ[X]} {z : ℂ}
    (hh : 2 ≤ h) (hb : HeightBound h p) (hk : 2 ≤ |p.leadingCoeff|)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) (him : z.im ≠ 0) :
    ‖z‖ ^ 2 < (h : ℝ) + 1 := by
  have hz0 : z ≠ 0 := by intro h; exact him (by simp [h])
  have hnpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  let P : ℝ[X] := p.reverse.map (Int.castRingHom ℝ)
  have hroot : Polynomial.aeval z⁻¹ P = 0 := by
    have hr := (reciprocal_root_iff p hz0).mpr hz
    simpa [P, Polynomial.aeval_def, Polynomial.eval₂_map] using hr
  have hconst : P.coeff 0 = (p.leadingCoeff : ℝ) := by
    simp [P, Polynomial.coeff_zero_reverse]
  have hheight : ∀ n, 0 < n → |P.coeff n| ≤ (h : ℝ) := by
    intro n _
    simp only [P, Polynomial.coeff_map, Int.coe_castRingHom]
    exact_mod_cast (heightBound_reverse hb n)
  have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hkR : (2 : ℝ) ≤ |(p.leadingCoeff : ℝ)| := by exact_mod_cast hk
  have hksq : (4 : ℝ) ≤ (p.leadingCoeff : ℝ) ^ 2 := by
    have hk2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2)
      (abs_nonneg (p.leadingCoeff : ℝ))).mpr hkR
    norm_num only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at hk2
    exact hk2
  have he := polynomial_two_zero_bound P (by linarith : (0 : ℝ) ≤ h)
    hheight hroot (reciprocal_nonreal him)
  rw [hconst, norm_inv, inv_pow, ← div_eq_mul_inv] at he
  have he' := (le_div_iff₀ (pow_pos hnpos 4)).mp he
  apply lt_of_not_ge
  intro hnot
  have hpow : ((h : ℝ) + 1) ^ 2 ≤ ‖z‖ ^ 4 := by
    have hm := mul_self_le_mul_self (by linarith : 0 ≤ (h : ℝ) + 1) hnot
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hpow (sq_nonneg (p.leadingCoeff : ℝ))
  have haux := mul_nonneg (sub_nonneg.mpr hksq)
    (show 0 ≤ (h : ℝ) ^ 2 + 2 * h - 3 by nlinarith)
  nlinarith

end ArithmeticTopology.ConjugatePairBound

#print axioms ArithmeticTopology.ConjugatePairBound.energy_reverse_quadratic
#print axioms ArithmeticTopology.ConjugatePairBound.coeff_sq_le_energy
#print axioms ArithmeticTopology.ConjugatePairBound.conjugate_pair_energy
#print axioms ArithmeticTopology.ConjugatePairBound.scaled_energy_le
#print axioms ArithmeticTopology.ConjugatePairBound.polynomial_two_zero_bound
#print axioms ArithmeticTopology.ConjugatePairBound.normalized_polynomial_two_zero_bound
#print axioms ArithmeticTopology.ConjugatePairBound.integer_nonmonic_root_norm_sq_lt
