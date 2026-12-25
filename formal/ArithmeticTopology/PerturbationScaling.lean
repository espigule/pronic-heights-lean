import ArithmeticTopology.MonicRootSeries
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Actual single-digit perturbations and the uniform monomial estimate used
when rescaling a bounded-height series near a multiple zero. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.PerturbationScaling

/-- A single admissible digit replacement preserves the actual alphabet. -/
theorem update_digit_bound {h : ℤ} {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) (N : ℕ) {ε : ℤ} (he : |d N+ε| ≤ h) :
    ∀ n, |Function.update d N (d N+ε) n| ≤ h := by
  intro n
  by_cases hn : n=N
  · subst n
    simpa using he
  · simpa [Function.update_of_ne hn] using hd n

/-- The replacement changes the normalized series by exactly one monomial.
The exponent is N+1 because the constant coefficient is fixed at one. -/
theorem integer_digit_function_update {h : ℤ} {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) (N : ℕ) (ε : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    RootSeries.integerDigitFunction (Function.update d N (d N+ε)) z =
      RootSeries.integerDigitFunction d z - (ε : ℂ)*z^(N+1) := by
  have hs := (MonicRootSeries.bounded_terms_summable d hd hz).hasSum.update N
    (((d N+ε : ℤ) : ℂ)*z^(N+1))
  have he : Function.update (fun n => (d n : ℂ)*z^(n+1)) N
      (((d N+ε : ℤ) : ℂ)*z^(N+1)) =
      (fun n => ((Function.update d N (d N+ε) n : ℤ) : ℂ)*z^(n+1)) := by
    funext n
    by_cases hn : n=N
    · subst n
      simp
    · simp [Function.update_of_ne hn]
  rw [he] at hs
  unfold RootSeries.integerDigitFunction
  rw [hs.tsum_eq]
  push_cast
  ring

/-- A binomial norm estimate proved directly from the exact recurrence. -/
theorem norm_one_add_pow_sub_one_le (w : ℂ) (n : ℕ) :
    ‖(1+w)^n-1‖ ≤ (1+‖w‖)^n-1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hid : (1+w)^(n+1)-1 = ((1+w)^n-1)*(1+w)+w := by
      rw [pow_succ]
      ring
    rw [hid]
    calc
      ‖((1+w)^n-1)*(1+w)+w‖ ≤ ‖((1+w)^n-1)*(1+w)‖+‖w‖ := norm_add_le _ _
      _ = ‖(1+w)^n-1‖*‖1+w‖+‖w‖ := by rw [norm_mul]
      _ ≤ ((1+‖w‖)^n-1)*(1+‖w‖)+‖w‖ := by
        have hnorm : ‖1+w‖ ≤ 1+‖w‖ := by simpa using norm_add_le (1 : ℂ) w
        exact add_le_add_right (mul_le_mul ih hnorm (norm_nonneg _)
          (le_trans (norm_nonneg _) ih)) _
      _ = (1+‖w‖)^(n+1)-1 := by rw [pow_succ]; ring

/-- The binomial estimate is bounded by a continuous exponential error. -/
theorem norm_scaled_monomial_error_le (n : ℕ) (a : ℝ) (w : ℂ) :
    ‖(1+(a : ℂ)*w)^n-1‖ ≤ Real.exp ((n : ℝ)*|a| *‖w‖)-1 := by
  have hb := norm_one_add_pow_sub_one_le ((a : ℂ)*w) n
  have he : (1+‖(a : ℂ)*w‖)^n ≤ Real.exp ((n : ℝ)*|a| *‖w‖) := by
    calc
      (1+‖(a : ℂ)*w‖)^n ≤ (Real.exp ‖(a : ℂ)*w‖)^n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖(a : ℂ)*w‖]) n
      _ = Real.exp ((n : ℝ)*|a| *‖w‖) := by
        rw [← Real.exp_nat_mul]
        congr 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        ring
  exact hb.trans (sub_le_sub_right he 1)

/-- If n times the perturbation size tends to zero, its normalized monomial
converges uniformly to one on every fixed closed disk. -/
theorem scaled_monomials_tendstoUniformlyOn {a : ℕ → ℝ}
    (ha : Tendsto (fun n : ℕ => (n : ℝ)*|a n|) atTop (𝓝 0)) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => fun w : ℂ => (1+(a n : ℂ)*w)^n)
      (fun _ => 1) atTop (closedBall 0 R) := by
  have he : Tendsto (fun n : ℕ => Real.exp ((n : ℝ)*|a n| *R)-1) atTop (𝓝 0) := by
    simpa using ((Real.continuous_exp.tendsto 0).comp (by simpa using ha.mul_const R)).sub_const 1
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hevent := he.eventually (eventually_lt_nhds hε)
  filter_upwards [hevent] with n hn w hw
  have hwR : ‖w‖ ≤ R := by simpa using hw
  have herror := norm_scaled_monomial_error_le n (a n) w
  have hmono : Real.exp ((n : ℝ)*|a n| *‖w‖) ≤ Real.exp ((n : ℝ)*|a n| *R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hwR (by positivity))
  rw [dist_eq_norm, norm_sub_rev]
  exact lt_of_le_of_lt (herror.trans (sub_le_sub_right hmono 1)) hn

/-- In particular, the geometric scales used for multiple-zero perturbations
satisfy the required uniform monomial limit. -/
theorem geometric_scaled_monomials_tendstoUniformlyOn (C R : ℝ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    TendstoUniformlyOn (fun n : ℕ => fun w : ℂ =>
      (1+((C*q^n : ℝ) : ℂ)*w)^n) (fun _ => 1) atTop (closedBall 0 R) := by
  apply scaled_monomials_tendstoUniformlyOn
  have hlim := (tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul |C|
  convert hlim using 1
  · ext n
    rw [abs_mul, abs_of_nonneg (pow_nonneg hq0 n)]
    ring
  · ring

/-- Shrinking affine disks turn continuity at one point into uniform
convergence on any fixed rescaled disk. This controls the analytic remainder. -/
theorem continuous_rescaling_tendstoUniformlyOn {g : ℂ → ℂ} {c : ℂ}
    (hg : ContinuousAt g c) {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => fun w : ℂ => g (c+a n*w))
      (fun _ => g c) atTop (closedBall 0 R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hgδ⟩ := Metric.continuousAt_iff.mp hg ε hε
  have hs : Tendsto (fun n => ‖a n‖*(|R|+1)) atTop (𝓝 0) := by
    simpa using ha.norm.mul_const (|R|+1)
  filter_upwards [hs.eventually (eventually_lt_nhds hδ)] with n hn w hw
  rw [dist_comm]
  apply hgδ
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul]
  have hwR : ‖w‖ ≤ R := by simpa using hw
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self R] : ‖w‖ ≤ |R|+1) (norm_nonneg _)) hn

end ArithmeticTopology.PerturbationScaling

#print axioms ArithmeticTopology.PerturbationScaling.update_digit_bound
#print axioms ArithmeticTopology.PerturbationScaling.integer_digit_function_update
#print axioms ArithmeticTopology.PerturbationScaling.norm_one_add_pow_sub_one_le
#print axioms ArithmeticTopology.PerturbationScaling.norm_scaled_monomial_error_le
#print axioms ArithmeticTopology.PerturbationScaling.scaled_monomials_tendstoUniformlyOn
#print axioms ArithmeticTopology.PerturbationScaling.geometric_scaled_monomials_tendstoUniformlyOn
#print axioms ArithmeticTopology.PerturbationScaling.continuous_rescaling_tendstoUniformlyOn
