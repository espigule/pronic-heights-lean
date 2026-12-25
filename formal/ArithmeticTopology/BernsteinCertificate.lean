import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational Bernstein certificates imply inequalities at every real point

The conversion from a power polynomial to Bernstein coefficients is not trusted:
a certificate supplies a rational polynomial identity, checked by the kernel.
Coefficient comparisons are finite rational propositions. The soundness theorem
transfers those comparisons to the complete real interval, including endpoints.
-/

namespace ArithmeticTopology.BernsteinCertificate

open scoped Polynomial BigOperators
open Polynomial

/-- Executable exact-rational comparison of every Bernstein coefficient. -/
def coefficientsPass (n : ℕ) (coeff : Fin (n + 1) → ℚ) (margin : ℚ) : Bool :=
  decide (∀ i, margin ≤ coeff i)

/-- The Boolean coefficient check reflects the finite rational proposition. -/
theorem coefficientsPass_iff (n : ℕ) (coeff : Fin (n + 1) → ℚ) (margin : ℚ) :
    coefficientsPass n coeff margin = true ↔ ∀ i, margin ≤ coeff i := by
  simp [coefficientsPass]

/-- Executable ordered-partition check; no sorting or omitted-gap convention is trusted. -/
def intervalChainCheck (a b : ℚ) : List (ℚ × ℚ) → Bool
  | [] => decide (a = b)
  | c :: cs => decide (a = c.1 ∧ c.1 < c.2) && intervalChainCheck c.2 b cs

/-- Accepted chains cover every point after their left endpoint. -/
theorem chain_covers_open_left (a b : ℚ) (cells : List (ℚ × ℚ))
    (hchain : intervalChainCheck a b cells = true)
    (x : ℝ) (hxa : (a : ℝ) < x) (hxb : x ≤ (b : ℝ)) :
    ∃ c ∈ cells, (c.1 : ℝ) ≤ x ∧ x ≤ (c.2 : ℝ) := by
  induction cells generalizing a with
  | nil =>
      simp only [intervalChainCheck, decide_eq_true_eq] at hchain
      subst a
      exact False.elim (not_lt_of_ge hxb hxa)
  | cons c cs ih =>
      simp only [intervalChainCheck, Bool.and_eq_true, decide_eq_true_eq] at hchain
      obtain ⟨⟨ha, _hc⟩, htail⟩ := hchain
      by_cases hxr : x ≤ (c.2 : ℝ)
      · exact ⟨c, List.mem_cons_self, by simpa [ha] using hxa.le, hxr⟩
      · obtain ⟨d, hd, hdl, hdr⟩ := ih c.2 htail (lt_of_not_ge hxr)
        exact ⟨d, List.mem_cons_of_mem c hd, hdl, hdr⟩

/-- Accepted nondegenerate chains cover the entire closed real interval. -/
theorem chain_covers_closed (a b : ℚ) (hab : a < b) (cells : List (ℚ × ℚ))
    (hchain : intervalChainCheck a b cells = true)
    (x : ℝ) (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    ∃ c ∈ cells, (c.1 : ℝ) ≤ x ∧ x ≤ (c.2 : ℝ) := by
  by_cases hax : (a : ℝ) < x
  · exact chain_covers_open_left a b cells hchain x hax hxb
  · have hxeq : x = (a : ℝ) := le_antisymm (le_of_not_gt hax) hxa
    cases cells with
    | nil =>
        simp only [intervalChainCheck, decide_eq_true_eq] at hchain
        exact False.elim (ne_of_lt hab hchain)
    | cons c cs =>
        simp only [intervalChainCheck, Bool.and_eq_true, decide_eq_true_eq] at hchain
        obtain ⟨⟨ha, hc⟩, _⟩ := hchain
        refine ⟨c, List.mem_cons_self, ?_, ?_⟩
        · simp [hxeq, ha]
        · rw [hxeq, ha]
          exact_mod_cast hc.le

noncomputable section

/-- Affine parametrization of the rational interval `[a,b]`. -/
def affine (a b : ℚ) : ℚ[X] := C a + C (b - a) * X

/-- Polynomial reconstructed from rational Bernstein coefficients. -/
def expansion (n : ℕ) (coeff : Fin (n + 1) → ℚ) : ℚ[X] :=
  ∑ i : Fin (n + 1), C (coeff i) * bernsteinPolynomial ℚ n i

/-- The actual real Bernstein weight, retaining its polynomial meaning. -/
def weight (n i : ℕ) (t : ℝ) : ℝ := (bernsteinPolynomial ℝ n i).eval t

/-- Every Bernstein weight is nonnegative throughout the closed unit interval. -/
theorem weight_nonneg (n i : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ weight n i t := by
  simp only [weight, bernsteinPolynomial, eval_mul, eval_natCast, eval_pow,
    eval_X, eval_sub, eval_one]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ht0 _))
    (pow_nonneg (sub_nonneg.mpr ht1) _)

/-- Partition of unity, valid also at the interval endpoints. -/
theorem weight_sum (n : ℕ) (t : ℝ) :
    (∑ i : Fin (n + 1), weight n i t) = 1 := by
  have h := congrArg (fun p : ℝ[X] => p.eval t) (bernsteinPolynomial.sum ℝ n)
  simpa only [eval_finset_sum, eval_one, Finset.sum_range, weight] using h

/-- Evaluating the rational expansion commutes with casting to the reals. -/
theorem expansion_eval (n : ℕ) (coeff : Fin (n + 1) → ℚ) (t : ℝ) :
    (expansion n coeff).eval₂ (Rat.castHom ℝ) t =
      ∑ i : Fin (n + 1), (coeff i : ℝ) * weight n i t := by
  simp [expansion, weight, bernsteinPolynomial, eval₂_finset_sum, eval_finset_sum, eval₂_pow, eval₂_sub]

/-- Lower coefficient bounds give a lower bound for the entire real polynomial. -/
theorem expansion_lower_bound (n : ℕ) (coeff : Fin (n + 1) → ℚ)
    (margin : ℚ) (hcoeff : ∀ i, margin ≤ coeff i)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (margin : ℝ) ≤ (expansion n coeff).eval₂ (Rat.castHom ℝ) t := by
  rw [expansion_eval]
  calc
    (margin : ℝ) = (margin : ℝ) * (∑ i : Fin (n + 1), weight n i t) := by
      rw [weight_sum, mul_one]
    _ = ∑ i : Fin (n + 1), (margin : ℝ) * weight n i t := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcoeff i) (weight_nonneg n i t ht0 ht1)

/-- Tensor Bernstein reconstruction with the first variable in the outer ring. -/
def tensorExpansion (n m : ℕ) (coeff : Fin (n + 1) → Fin (m + 1) → ℚ) : ℚ[X][X] :=
  ∑ i : Fin (n + 1), C (expansion m (coeff i)) * bernsteinPolynomial ℚ[X] n i

/-- Real evaluation of a rational bivariate polynomial in nested polynomial form. -/
def tensorEval (p : ℚ[X][X]) (t u : ℝ) : ℝ :=
  p.eval₂ (eval₂RingHom (Rat.castHom ℝ) u) t

/-- The tensor reconstruction evaluates as a weighted sum of univariate evaluations. -/
theorem tensor_expansion_eval (n m : ℕ)
    (coeff : Fin (n + 1) → Fin (m + 1) → ℚ) (t u : ℝ) :
    tensorEval (tensorExpansion n m coeff) t u =
      ∑ i : Fin (n + 1), (expansion m (coeff i)).eval₂ (Rat.castHom ℝ) u *
        weight n i t := by
  simp [tensorEval, tensorExpansion, weight, bernsteinPolynomial,
    eval₂_finset_sum, eval₂_pow, eval₂_sub]

/-- Tensor Bernstein coefficient bounds hold throughout the closed real unit square. -/
theorem tensor_lower_bound (n m : ℕ)
    (coeff : Fin (n + 1) → Fin (m + 1) → ℚ) (margin : ℚ)
    (hc : ∀ i j, margin ≤ coeff i j)
    (t u : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (margin : ℝ) ≤ tensorEval (tensorExpansion n m coeff) t u := by
  rw [tensor_expansion_eval]
  calc
    (margin : ℝ) = (margin : ℝ) * (∑ i : Fin (n + 1), weight n i t) := by
      rw [weight_sum, mul_one]
    _ = ∑ i : Fin (n + 1), (margin : ℝ) * weight n i t := Finset.mul_sum ..
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right
        (expansion_lower_bound m (coeff i) margin (hc i) u hu0 hu1)
        (weight_nonneg n i t ht0 ht1)

/-- Soundness for a checked rational polynomial identity in two variables. -/
theorem tensor_certificate_sound (p : ℚ[X][X]) (n m : ℕ)
    (coeff : Fin (n + 1) → Fin (m + 1) → ℚ) (margin : ℚ)
    (hcoeff : ∀ i, coefficientsPass m (coeff i) margin = true)
    (hidentity : p = tensorExpansion n m coeff)
    (t u : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (margin : ℝ) ≤ tensorEval p t u := by
  rw [hidentity]
  apply tensor_lower_bound n m coeff margin _ t u ht0 ht1 hu0 hu1
  intro i
  exact (coefficientsPass_iff m (coeff i) margin).mp (hcoeff i)

/-- Power basis on a half-line, tensor Bernstein basis on two bounded variables. -/
def powerTensorExpansion (d n m : ℕ)
    (coeff : Fin (d + 1) → Fin (n + 1) → Fin (m + 1) → ℚ) : ℚ[X][X][X] :=
  ∑ k : Fin (d + 1), C (tensorExpansion n m (coeff k)) * X ^ (k : ℕ)

/-- Real evaluation of the three rational variables, with the power variable outermost. -/
def powerTensorEval (p : ℚ[X][X][X]) (z t u : ℝ) : ℝ :=
  p.eval₂ (eval₂RingHom (eval₂RingHom (Rat.castHom ℝ) u) t) z

/-- Power/tensor reconstruction is an exact polynomial identity under real evaluation. -/
theorem power_tensor_expansion_eval (d n m : ℕ)
    (coeff : Fin (d + 1) → Fin (n + 1) → Fin (m + 1) → ℚ) (z t u : ℝ) :
    powerTensorEval (powerTensorExpansion d n m coeff) z t u =
      ∑ k : Fin (d + 1), tensorEval (tensorExpansion n m (coeff k)) t u * z ^ (k : ℕ) := by
  simp [powerTensorEval, powerTensorExpansion, tensorEval, eval₂_finset_sum, eval₂_pow]

/-- Coefficient criterion used by the all-scale power/Bernstein certificates.
The constant power layer has a positive uniform margin; every higher power layer
is nonnegative. This proves a bound at every nonnegative real power parameter. -/
theorem power_tensor_lower_bound (d n m : ℕ)
    (coeff : Fin (d + 1) → Fin (n + 1) → Fin (m + 1) → ℚ) (margin : ℚ)
    (hcoeff : ∀ k i j, 0 ≤ coeff k i j)
    (hconstant : ∀ i j, margin ≤ coeff 0 i j)
    (z t u : ℝ) (hz : 0 ≤ z) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (margin : ℝ) ≤ powerTensorEval (powerTensorExpansion d n m coeff) z t u := by
  rw [power_tensor_expansion_eval, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, mul_one]
  apply le_add_of_le_of_nonneg
  · exact tensor_lower_bound n m (coeff 0) margin hconstant t u ht0 ht1 hu0 hu1
  · apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg
    · simpa only [Rat.cast_zero] using
        tensor_lower_bound n m (coeff k.succ) 0 (hcoeff k.succ) t u ht0 ht1 hu0 hu1
    · exact pow_nonneg hz _

/-- Universal soundness of strict all-scale power/tensor coefficient certificates. -/
theorem power_tensor_certificate_positive (p : ℚ[X][X][X]) (d n m : ℕ)
    (coeff : Fin (d + 1) → Fin (n + 1) → Fin (m + 1) → ℚ) (margin : ℚ)
    (hm : 0 < margin)
    (hcheck : ∀ k i, coefficientsPass m (coeff k i) 0 = true)
    (hconstant : ∀ i, coefficientsPass m (coeff 0 i) margin = true)
    (hidentity : p = powerTensorExpansion d n m coeff)
    (z t u : ℝ) (hz : 0 ≤ z) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 < powerTensorEval p z t u := by
  rw [hidentity]
  apply lt_of_lt_of_le (show (0 : ℝ) < (margin : ℝ) by exact_mod_cast hm)
  apply power_tensor_lower_bound d n m coeff margin _ _ z t u hz ht0 ht1 hu0 hu1
  · intro k i
    exact (coefficientsPass_iff m (coeff k i) 0).mp (hcheck k i)
  · intro i
    exact (coefficientsPass_iff m (coeff 0 i) margin).mp (hconstant i)

/-- A rational certificate: finite comparisons and a polynomial identity. -/
def LowerCertificate (p : ℚ[X]) (a b : ℚ) (n : ℕ)
    (coeff : Fin (n + 1) → ℚ) (margin : ℚ) : Prop :=
  a < b ∧ (∀ i, margin ≤ coeff i) ∧ p.comp (affine a b) = expansion n coeff

/-- A strictly positive rational certificate. -/
def StrictCertificate (p : ℚ[X]) (a b : ℚ) (n : ℕ)
    (coeff : Fin (n + 1) → ℚ) (margin : ℚ) : Prop :=
  0 < margin ∧ LowerCertificate p a b n coeff margin

/-- The interval substitution lands in `[0,1]` and reconstructs the point. -/
theorem affine_coordinate (a b : ℚ) (hab : a < b) (x : ℝ)
    (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    0 ≤ (x - a) / (b - a) ∧ (x - a) / (b - a) ≤ 1 ∧
      (affine a b).eval₂ (Rat.castHom ℝ) ((x - a) / (b - a)) = x := by
  have hba : (0 : ℝ) < (b : ℝ) - a := by exact_mod_cast sub_pos.mpr hab
  refine ⟨div_nonneg (sub_nonneg.mpr hxa) hba.le,
    (div_le_one hba).mpr (by linarith), ?_⟩
  simp only [affine, eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
  change (a : ℝ) + ((b - a : ℚ) : ℝ) * ((x - a) / (b - a)) = x
  push_cast
  field_simp

/-- Soundness on every real point, not merely rational endpoints or sample points. -/
theorem lower_certificate_sound (p : ℚ[X]) (a b : ℚ) (n : ℕ)
    (coeff : Fin (n + 1) → ℚ) (margin : ℚ)
    (hcert : LowerCertificate p a b n coeff margin)
    (x : ℝ) (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    (margin : ℝ) ≤ p.eval₂ (Rat.castHom ℝ) x := by
  obtain ⟨hab, hc, he⟩ := hcert
  obtain ⟨ht0, ht1, hx⟩ := affine_coordinate a b hab x hxa hxb
  have h := expansion_lower_bound n coeff margin hc ((x - a) / (b - a)) ht0 ht1
  rw [← he, eval₂_comp, hx] at h
  exact h

/-- A positive rational margin certifies strict positivity on the whole closed interval. -/
theorem strict_certificate_sound (p : ℚ[X]) (a b : ℚ) (n : ℕ)
    (coeff : Fin (n + 1) → ℚ) (margin : ℚ)
    (hcert : StrictCertificate p a b n coeff margin)
    (x : ℝ) (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    0 < p.eval₂ (Rat.castHom ℝ) x := by
  exact lt_of_lt_of_le (by exact_mod_cast hcert.1)
    (lower_certificate_sound p a b n coeff margin hcert.2 x hxa hxb)

/-- A zero-margin certificate certifies nonnegativity on the whole closed interval. -/
theorem nonnegative_certificate_sound (p : ℚ[X]) (a b : ℚ) (n : ℕ)
    (coeff : Fin (n + 1) → ℚ)
    (hcert : LowerCertificate p a b n coeff 0)
    (x : ℝ) (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    0 ≤ p.eval₂ (Rat.castHom ℝ) x := by
  simpa only [Rat.cast_zero] using
    lower_certificate_sound p a b n coeff 0 hcert x hxa hxb

/-- Boolean coefficient checking plus a checked polynomial identity is a sound verifier. -/
theorem checked_polynomial_lower_bound (p : ℚ[X]) (a b : ℚ) (n : ℕ)
    (coeff : Fin (n + 1) → ℚ) (margin : ℚ) (hab : a < b)
    (hcheck : coefficientsPass n coeff margin = true)
    (hidentity : p.comp (affine a b) = expansion n coeff)
    (x : ℝ) (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    (margin : ℝ) ≤ p.eval₂ (Rat.castHom ℝ) x := by
  apply lower_certificate_sound p a b n coeff margin _ x hxa hxb
  exact ⟨hab, (coefficientsPass_iff n coeff margin).mp hcheck, hidentity⟩

/-- A whole finite partition of certificates gives a global strict inequality. -/
theorem checked_partition_positive (p : ℚ[X]) (a b : ℚ) (hab : a < b)
    (cells : List (ℚ × ℚ)) (hchain : intervalChainCheck a b cells = true)
    (hcert : ∀ c ∈ cells, ∃ n : ℕ, ∃ coeff : Fin (n + 1) → ℚ, ∃ margin : ℚ,
      StrictCertificate p c.1 c.2 n coeff margin)
    (x : ℝ) (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    0 < p.eval₂ (Rat.castHom ℝ) x := by
  obtain ⟨c, hc, hcl, hcr⟩ := chain_covers_closed a b hab cells hchain x hxa hxb
  obtain ⟨n, coeff, margin, hs⟩ := hcert c hc
  exact strict_certificate_sound p c.1 c.2 n coeff margin hs x hcl hcr

end
end ArithmeticTopology.BernsteinCertificate

#print axioms ArithmeticTopology.BernsteinCertificate.weight_nonneg
#print axioms ArithmeticTopology.BernsteinCertificate.weight_sum
#print axioms ArithmeticTopology.BernsteinCertificate.expansion_eval
#print axioms ArithmeticTopology.BernsteinCertificate.expansion_lower_bound
#print axioms ArithmeticTopology.BernsteinCertificate.affine_coordinate
#print axioms ArithmeticTopology.BernsteinCertificate.lower_certificate_sound
#print axioms ArithmeticTopology.BernsteinCertificate.strict_certificate_sound
#print axioms ArithmeticTopology.BernsteinCertificate.nonnegative_certificate_sound

#print axioms ArithmeticTopology.BernsteinCertificate.coefficientsPass_iff
#print axioms ArithmeticTopology.BernsteinCertificate.chain_covers_open_left
#print axioms ArithmeticTopology.BernsteinCertificate.chain_covers_closed
#print axioms ArithmeticTopology.BernsteinCertificate.checked_polynomial_lower_bound
#print axioms ArithmeticTopology.BernsteinCertificate.checked_partition_positive

#print axioms ArithmeticTopology.BernsteinCertificate.tensor_expansion_eval

#print axioms ArithmeticTopology.BernsteinCertificate.tensor_lower_bound

#print axioms ArithmeticTopology.BernsteinCertificate.tensor_certificate_sound

#print axioms ArithmeticTopology.BernsteinCertificate.power_tensor_expansion_eval

#print axioms ArithmeticTopology.BernsteinCertificate.power_tensor_lower_bound

#print axioms ArithmeticTopology.BernsteinCertificate.power_tensor_certificate_positive
