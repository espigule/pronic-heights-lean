import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Elementary exponential estimates for the actual terminal return scales. -/
noncomputable section
namespace ArithmeticTopology.PronicScaleBounds

/-- Exponential growth dominates the linear numerator uniformly in the scale. -/
theorem linear_le_pow {x c : ℝ} (hx : 2≤x) (hc : 1≤c) (k : ℕ) :
    c+(k:ℝ)≤c*x^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 1≤x^k := one_le_pow₀ (by linarith : 1≤x)
    have hcp : 1≤c*x^k := by nlinarith
    have hmul := mul_nonneg (show 0≤x-2 by linarith)
      (show 0≤c*x^k by positivity)
    rw [pow_succ, Nat.cast_succ]
    nlinarith

/-- The two linear numerators in the left-return errors have geometric decay. -/
theorem scaled_linear_bounds {x : ℝ} (hx : 2≤x) {n : ℕ} (hn : 1≤n) :
    (n:ℝ)/x^n≤1/x ∧ ((n:ℝ)-1)/x^n≤1/x^2 := by
  have hx0 : 0<x := by linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  constructor
  · have hk := linear_le_pow hx (by norm_num : (1:ℝ)≤1) k
    rw [pow_add, pow_one]
    apply (div_le_div_iff₀ (mul_pos hx0 (pow_pos hx0 k)) hx0).mpr
    push_cast
    nlinarith
  · cases k with
    | zero => simp [sq_nonneg]
    | succ k =>
      have hk := linear_le_pow hx (by norm_num : (1:ℝ)≤1) k
      have he : 1+(k+1)=2+k := by omega
      rw [he,pow_add]
      apply (div_le_div_iff₀ (mul_pos (pow_pos hx0 2) (pow_pos hx0 k))
        (pow_pos hx0 2)).mpr
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg x)]

/-- All scale-dependent envelopes are bounded by their scale-four values. -/
theorem scale_four_bounds {ρ : ℝ} (hρ : 2≤ρ) {m : ℕ} (hm : 4≤m) :
    1/(2*ρ^(m-1))≤1/(2*ρ^3) ∧
    (m:ℝ)/(2*ρ^(m-1))≤4/(2*ρ^3) ∧
    ((m:ℝ)+1)/(2*ρ^(m-1))≤5/(2*ρ^3) := by
  have hρ0 : 0<ρ := by linarith
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : 4+k-1=3+k := by omega
  rw [he,pow_add]
  have hp : 1≤ρ^k := one_le_pow₀ (by linarith : 1≤ρ)
  have h4 := linear_le_pow hρ (by norm_num : (1:ℝ)≤4) k
  have h5 := linear_le_pow hρ (by norm_num : (1:ℝ)≤5) k
  have hd : 0<2*ρ^3 := by positivity
  have hdk : 0<2*(ρ^3*ρ^k) := by positivity
  refine ⟨(div_le_div_iff₀ hdk hd).mpr ?_,
    (div_le_div_iff₀ hdk hd).mpr ?_,(div_le_div_iff₀ hdk hd).mpr ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp) hd.le]
  · push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) hd.le]
  · push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr h5) hd.le]

end ArithmeticTopology.PronicScaleBounds
#print axioms ArithmeticTopology.PronicScaleBounds.linear_le_pow
#print axioms ArithmeticTopology.PronicScaleBounds.scaled_linear_bounds
#print axioms ArithmeticTopology.PronicScaleBounds.scale_four_bounds
