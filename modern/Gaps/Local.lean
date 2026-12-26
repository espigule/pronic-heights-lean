import Gaps.Tails

/-!
# The derivative of `t f'(t)`

Double zeros are studied through the function `rder f t = t f'(t)`. Its derivative is
`K f t = ∑ (n+1)² f_{n+1} tⁿ` (`hasDerivAt_rder`), which changes slowly with `t` (`K_lip`). For the series
that matter here `K` is positive: they are strictly convex in the logarithmic sense.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

/-! ### The second logarithmic derivative -/

/-- The derivative of `t ↦ t f'(t)`. -/
def K (c : ℕ → ℤ) (t : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (c (n + 1) : ℝ) * t ^ n

theorem summable_sq {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * r ^ n := by
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (r := r) (by rwa [Real.norm_of_nonneg h0.le])
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_of_nonneg h0.le])
  have h4 := summable_geometric_of_lt_one h0.le h1
  refine ((h2.add (h3.mul_left 2)).add h4).congr fun n => ?_
  ring

theorem summable_K {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (c (n + 1) : ℝ) * t ^ n := by
  refine Summable.of_norm_bounded (g := _) ((summable_sq h0 h1).mul_left (B : ℝ)) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0.le n), abs_of_nonneg (sq_nonneg _)]
  have := mul_le_mul_of_nonneg_left (abs_coeff_le hc (n + 1))
    (mul_nonneg (sq_nonneg ((n : ℝ) + 1)) (pow_nonneg h0.le n))
  linarith

theorem rder_eq {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    rder c t = ∑' n : ℕ, ((n : ℝ) + 1) * (c (n + 1) : ℝ) * t ^ (n + 1) := by
  unfold rder
  rw [(summable_rder hc h0 h1).tsum_eq_zero_add]
  simp

theorem hasDerivAt_rder {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasDerivAt (rder c) (K c t) t := by
  obtain ⟨r, hr1, hr2⟩ := exists_between h1
  have hr0 : 0 < r := by linarith
  have hterm : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo 0 r →
      HasDerivAt (fun x : ℝ => ((n : ℝ) + 1) * (c (n + 1) : ℝ) * x ^ (n + 1))
        (((n : ℝ) + 1) ^ 2 * (c (n + 1) : ℝ) * y ^ n) y := fun n y _ => by
    have := (hasDerivAt_pow (n + 1) y).const_mul (((n : ℝ) + 1) * (c (n + 1) : ℝ))
    refine this.congr_deriv ?_
    rw [Nat.add_sub_cancel]; push_cast; ring
  have hbound : ∀ (n : ℕ) (y : ℝ), y ∈ Ioo 0 r →
      ‖((n : ℝ) + 1) ^ 2 * (c (n + 1) : ℝ) * y ^ n‖ ≤ (B : ℝ) * (((n : ℝ) + 1) ^ 2 * r ^ n) := by
    intro n y hy
    have hB : (0 : ℝ) ≤ B := le_trans (abs_nonneg _) (abs_coeff_le hc 0)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hy.1.le n),
      abs_of_nonneg (sq_nonneg _)]
    have h2 : y ^ n ≤ r ^ n := pow_le_pow_left₀ hy.1.le hy.2.le n
    have h3 := abs_coeff_le hc (n + 1)
    have h4 : 0 ≤ y ^ n := pow_nonneg hy.1.le n
    calc ((n : ℝ) + 1) ^ 2 * |(c (n + 1) : ℝ)| * y ^ n ≤ ((n : ℝ) + 1) ^ 2 * B * r ^ n :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) h2 h4 (by positivity)
      _ = _ := by ring
  have hsum : Summable fun n : ℕ => ((n : ℝ) + 1) * (c (n + 1) : ℝ) * t ^ (n + 1) := by
    refine ((summable_nat_add_iff 1).2 (summable_rder hc h0 h1)).congr fun n => ?_
    push_cast; ring
  have h2 := hasDerivAt_tsum_of_isPreconnected ((summable_sq hr0 hr2).mul_left (B : ℝ)) isOpen_Ioo
    isPreconnected_Ioo hterm hbound (⟨h0, hr1⟩ : t ∈ Ioo 0 r) hsum (⟨h0, hr1⟩ : t ∈ Ioo 0 r)
  refine (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds h0 h1] with y hy
  exact rder_eq hc hy.1 hy.2

/-- `∑ (n+1)(n+2)(n+3) τⁿ = 6/(1-τ)⁴`. -/
theorem hasSum_three {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (n + 2) * (n + 3) * τ ^ n) (6 / (1 - τ) ^ 4) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 3 (r := τ)
    (by rwa [Real.norm_of_nonneg h0.le])).mul_left 6
  convert h using 1
  · funext n
    have : ((n + 3).choose 3 : ℝ) = ((n : ℝ) + 3) * (n + 2) * (n + 1) / 6 := by
      have h2 : (n + 3).choose 3 * 6 = (n + 3) * (n + 2) * (n + 1) := by
        have := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
        simp only [Nat.descFactorial, Nat.factorial] at this
        have e1 : n + 3 - 2 = n + 1 := by omega
        have e2 : n + 3 - 1 = n + 2 := by omega
        rw [e1, e2] at this
        simp only [Nat.sub_zero, mul_one, Nat.succ_eq_add_one, zero_add] at this
        nlinarith [this]
      have h3 : (((n + 3).choose 3 * 6 : ℕ) : ℝ) = (((n + 3) * (n + 2) * (n + 1) : ℕ) : ℝ) := by rw [h2]
      push_cast at h3
      linarith
    rw [this]; ring
  · ring

theorem K_lip {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {x v τ : ℝ} (hx0 : 0 < x) (hv0 : 0 < v) (hx : x ≤ τ)
    (hv : v ≤ τ) (hτ : τ < 1) : |K c x - K c v| ≤ 6 * B / (1 - τ) ^ 4 * |x - v| := by
  have hτ0 : 0 < τ := hx0.trans_le hx
  have hB : (0 : ℝ) ≤ B := (abs_nonneg _).trans (abs_coeff_le hc 0)
  have hx1 := hx.trans_lt hτ
  have hv1 := hv.trans_lt hτ
  have sx := summable_K hc hx0 hx1
  have sv := summable_K hc hv0 hv1
  unfold K
  rw [sx.tsum_eq_zero_add, sv.tsum_eq_zero_add]
  have sx' := (summable_nat_add_iff 1).2 sx
  have sv' := (summable_nat_add_iff 1).2 sv
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub, ← sx'.tsum_sub sv']
  have hs := ((hasSum_three hτ0 hτ).mul_left (B : ℝ)).mul_right |x - v|
  have e : 6 * B / (1 - τ) ^ 4 * |x - v| = B * (6 / (1 - τ) ^ 4) * |x - v| := by ring
  rw [e, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h2 := abs_pow_sub_pow_le hx0.le hv0.le hx hv n
  have h3 : (0 : ℝ) ≤ τ ^ n * |x - v| := by positivity
  push_cast
  calc ((n : ℝ) + 1 + 1) ^ 2 * |(c (n + 1 + 1) : ℝ)| * |x ^ (n + 1) - v ^ (n + 1)|
      ≤ ((n : ℝ) + 1 + 1) ^ 2 * B * ((n + 1) * τ ^ n * |x - v|) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (abs_coeff_le hc _) (sq_nonneg _)) h2 (abs_nonneg _)
          (by positivity)
    _ ≤ B * ((n + 1) * (n + 2) * (n + 3) * τ ^ n) * |x - v| := by
        have : ((n : ℝ) + 1 + 1) ^ 2 * (n + 1) ≤ (n + 1) * (n + 2) * (n + 3) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hB h3)]

end

end Pronic.Gaps
