import ArithmeticTopology.InvariantOrbits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Bounded two-coordinate continuation and its digit series

The variables are the manuscript's `P,V` coordinates and the digits are
indexed from zero here: `d n` is the paper's `d_(n+1)`. The two recurrences
are exactly equation (seven:eq:real-map). This module proves finite-tail
identities and their infinite limits from boundedness, rather than assuming
that a series representation exists.
-/

noncomputable section
open Filter Finset
open scoped Topology

namespace ArithmeticTopology.Continuation

/-- The real two-coordinate recurrence used in the order-seven continuation. -/
def JetOrbit (x : ℝ) (d P V : ℕ → ℝ) : Prop :=
  (∀ n, P (n+1) = x * P n - d n) ∧
  (∀ n, V (n+1) = x * V n + P (n+1))

/-- The exact finite remainder identity, before taking any limit. -/
theorem finite_value_tail {x : ℝ} (hx : x ≠ 0) {d P V : ℕ → ℝ}
    (horbit : JetOrbit x d P V) (n : ℕ) :
    ∑ k ∈ range n, d k * (x⁻¹)^(k+1) = P 0 - P n * (x⁻¹)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, horbit.1 n, pow_succ]
    have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    calc
      P 0 - P n * x⁻¹ ^ n + d n * (x⁻¹ ^ n * x⁻¹) =
          P 0 - (x * x⁻¹) * P n * x⁻¹ ^ n + d n * (x⁻¹ ^ n * x⁻¹) := by rw [hxi]; ring
      _ = P 0 - (x * P n - d n) * (x⁻¹ ^ n * x⁻¹) := by ring

/-- The exact weighted identity recording the derivative coordinate. -/
theorem finite_weighted_tail {x : ℝ} (hx : x ≠ 0) {d P V : ℕ → ℝ}
    (horbit : JetOrbit x d P V) (n : ℕ) :
    ∑ k ∈ range n, (k+1 : ℝ) * d k * (x⁻¹)^(k+1) =
      P 0 - V 0 + (V n - (n+1 : ℝ) * P n) * (x⁻¹)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, horbit.2 n, horbit.1 n, pow_succ]
    push_cast
    have hxi : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
    calc
      P 0 - V 0 + (V n - ((n:ℝ)+1) * P n) * x⁻¹^n +
          ((n:ℝ)+1) * d n * (x⁻¹^n*x⁻¹) =
          P 0 - V 0 + (x*x⁻¹) * (V n - ((n:ℝ)+1) * P n) * x⁻¹^n +
          ((n:ℝ)+1) * d n * (x⁻¹^n*x⁻¹) := by rw [hxi]; ring
      _ = P 0 - V 0 + (x*V n + (x*P n-d n) -
          ((n:ℝ)+1+1)*(x*P n-d n)) * (x⁻¹^n*x⁻¹) := by ring

/-- A uniformly bounded sequence times a nonnegative null sequence vanishes. -/
theorem bounded_mul_null {a b : ℕ → ℝ} {B : ℝ}
    (ha : ∀ n, |a n| ≤ B) (hb : ∀ n, 0 ≤ b n)
    (hb0 : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => a n * b n) atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n : ℕ => ?_) (by simpa using hb0.const_mul B)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb _)]
  exact mul_le_mul_of_nonneg_right (ha n) (hb n)

/-- Exponential decay dominates any bounded remainder. -/
theorem bounded_geometric_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P : ℕ → ℝ} {B : ℝ} (hP : ∀ n, |P n| ≤ B) :
    Tendsto (fun n : ℕ => P n * r^n) atTop (𝓝 0) :=
  bounded_mul_null hP (fun n : ℕ => pow_nonneg hr0 n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)

/-- The extra linear factor in the derivative coordinate still decays. -/
theorem bounded_weighted_geometric_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {P : ℕ → ℝ} {B : ℝ} (hP : ∀ n, |P n| ≤ B) :
    Tendsto (fun n : ℕ => P n * ((n:ℝ) * r^n)) atTop (𝓝 0) :=
  bounded_mul_null hP (fun n : ℕ => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 n))
    (tendsto_self_mul_const_pow_of_lt_one hr0 hr1)


/-- Absolute summability follows from a bounded coefficient sequence and a
nonnegative summable comparison sequence. -/
theorem bounded_product_abs_summable {a b : ℕ → ℝ} {B : ℝ}
    (ha : ∀ n, |a n| ≤ B) (hb : ∀ n, 0 ≤ b n) (hs : Summable b) :
    Summable (fun n : ℕ => ‖a n * b n‖) := by
  apply Summable.of_nonneg_of_le (fun n : ℕ => norm_nonneg (a n * b n))
      (fun n : ℕ => ?_) (hs.mul_left B)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb _)]
  exact mul_le_mul_of_nonneg_right (ha n) (hb n)

/-- Every bounded digit sequence gives an absolutely convergent power series
at each real parameter strictly inside the unit interval. -/
theorem digit_series_abs_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {d : ℕ → ℝ} {H : ℝ} (hd : ∀ n, |d n| ≤ H) :
    Summable (fun n : ℕ => ‖d n * r^(n+1)‖) := by
  apply bounded_product_abs_summable hd (fun n : ℕ => pow_nonneg hr0 (n+1))
  have hs : Summable (fun n : ℕ => r^n) :=
    summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  simpa only [pow_succ] using hs.mul_right r

/-- The weighted digit series is absolutely convergent as well. -/
theorem weighted_digit_series_abs_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {d : ℕ → ℝ} {H : ℝ} (hd : ∀ n, |d n| ≤ H) :
    Summable (fun n : ℕ => ‖(n+1 : ℝ) * d n * r^(n+1)‖) := by
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hs : Summable (fun n : ℕ => r^n) := summable_geometric_of_norm_lt_one hrnorm
  have hns : Summable (fun n : ℕ => (n:ℝ) * r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hrnorm
  have hcomp : Summable (fun n : ℕ => (n+1 : ℝ) * r^(n+1)) := by
    convert (hns.add hs).mul_right r using 1
    ext n
    simp only [pow_succ]
    ring
  have h := bounded_product_abs_summable hd
    (fun n : ℕ => mul_nonneg (by positivity : (0:ℝ) ≤ n+1) (pow_nonneg hr0 (n+1))) hcomp
  convert h using 1
  ext n
  congr 1
  ring

/-- Bounded two-coordinate continuation determines both convergent digit sums.
No convergence or digit-series representation is a hypothesis. -/
theorem bounded_jet_hasSums {x : ℝ} (hx : 1 < x) {d P V : ℕ → ℝ}
    {B H : ℝ} (horbit : JetOrbit x d P V)
    (hP : ∀ n, |P n| ≤ B) (hV : ∀ n, |V n| ≤ B)
    (hd : ∀ n, |d n| ≤ H) :
    HasSum (fun n : ℕ => d n * (x⁻¹)^(n+1)) (P 0) ∧
    HasSum (fun n : ℕ => (n+1 : ℝ) * d n * (x⁻¹)^(n+1)) (P 0 - V 0) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hr0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hr1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hp0 := bounded_geometric_tail hr0 hr1 hP
  have hv0 := bounded_geometric_tail hr0 hr1 hV
  have hnp0 := bounded_weighted_geometric_tail hr0 hr1 hP
  constructor
  · apply (hasSum_iff_tendsto_nat_of_summable_norm
      (digit_series_abs_summable hr0 hr1 hd)).mpr
    simp_rw [finite_value_tail hx0.ne' horbit]
    simpa using tendsto_const_nhds.sub hp0
  · apply (hasSum_iff_tendsto_nat_of_summable_norm
      (weighted_digit_series_abs_summable hr0 hr1 hd)).mpr
    simp_rw [finite_weighted_tail hx0.ne' horbit]
    have ht : Tendsto (fun n : ℕ => (V n - (n+1 : ℝ)*P n) * (x⁻¹)^n)
        atTop (𝓝 0) := by
      convert hv0.sub (hnp0.add hp0) using 1 <;> try simp
      ext n
      ring
    simpa using tendsto_const_nhds.add ht

/-- Starting at `(1,1)` forces the digit sum to equal one and the
weighted derivative sum to vanish. -/
theorem unit_start_zero_and_weighted_derivative {x : ℝ} (hx : 1 < x)
    {d P V : ℕ → ℝ} {B H : ℝ} (horbit : JetOrbit x d P V)
    (hP : ∀ n, |P n| ≤ B) (hV : ∀ n, |V n| ≤ B)
    (hd : ∀ n, |d n| ≤ H) (hP0 : P 0 = 1) (hV0 : V 0 = 1) :
    (1 - ∑' n : ℕ, d n * (x⁻¹)^(n+1) = 0) ∧
    (∑' n : ℕ, (n+1 : ℝ) * d n * (x⁻¹)^(n+1)) = 0 := by
  obtain ⟨hp, hv⟩ := bounded_jet_hasSums hx horbit hP hV hd
  constructor
  · rw [hp.tsum_eq, hP0, sub_self]
  · rw [hv.tsum_eq, hP0, hV0, sub_self]


/-- The actual termwise derivative of a bounded-coefficient digit series.
The proof supplies a summable derivative bound on a larger open interval. -/
theorem hasDerivAt_digit_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {d : ℕ → ℝ} {H : ℝ} (hd : ∀ n, |d n| ≤ H) :
    HasDerivAt (fun z : ℝ => ∑' n : ℕ, d n * z^(n+1))
      (∑' n : ℕ, d n * (n+1 : ℝ) * r^n) r := by
  let R : ℝ := (r+1)/2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hrR : r < R := by dsimp [R]; linarith
  have hRnorm : ‖R‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hR0] using hR1
  have hs : Summable (fun n : ℕ => R^n) := summable_geometric_of_norm_lt_one hRnorm
  have hns : Summable (fun n : ℕ => (n:ℝ) * R^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hRnorm
  have hbound : Summable (fun n : ℕ => H * (n+1 : ℝ) * R^n) := by
    convert (hns.add hs).mul_left H using 1
    ext n
    ring
  apply hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun z : ℝ => d n * z^(n+1))
    (g' := fun n : ℕ => fun z : ℝ => d n * (n+1:ℝ) * z^n)
    (t := Set.Ioo (-R) R)
    (y₀ := 0) hbound isOpen_Ioo isPreconnected_Ioo
  · intro n y _hy
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_assoc] using
      (hasDerivAt_pow (n+1) y).const_mul (d n)
  · intro n y hy
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    have hn : (0:ℝ) ≤ n+1 := by positivity
    calc
      ‖d n * (n+1:ℝ) * y^n‖ = |d n| * (n+1:ℝ) * |y|^n := by
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hn]
      _ ≤ H * (n+1:ℝ) * R^n :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hd n) hn)
          (pow_le_pow_left₀ (abs_nonneg y) hyR n)
          (pow_nonneg (abs_nonneg y) n)
          (mul_nonneg ((abs_nonneg (d n)).trans (hd n)) hn)
  · exact ⟨neg_neg_of_pos hR0, hR0⟩
  · simpa using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))
  · exact ⟨by linarith, hrR⟩

/-- The normalized restricted power series defined by the orbit digits. -/
def digitFunction (d : ℕ → ℝ) (z : ℝ) : ℝ :=
  1 - ∑' n : ℕ, d n * z^(n+1)

/-- A bounded real jet starting at `(1,1)` gives a genuine differentiable
power series with a double zero at the reciprocal parameter. -/
theorem bounded_jet_double_zero {x : ℝ} (hx : 1 < x)
    {d P V : ℕ → ℝ} {B H : ℝ} (horbit : JetOrbit x d P V)
    (hP : ∀ n, |P n| ≤ B) (hV : ∀ n, |V n| ≤ B)
    (hd : ∀ n, |d n| ≤ H) (hP0 : P 0 = 1) (hV0 : V 0 = 1) :
    digitFunction d x⁻¹ = 0 ∧ HasDerivAt (digitFunction d) 0 x⁻¹ := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hr0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hr1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  obtain ⟨hval, hweight⟩ := unit_start_zero_and_weighted_derivative hx
    horbit hP hV hd hP0 hV0
  have hdsum : (∑' n : ℕ, d n * (n+1:ℝ) * (x⁻¹)^n) = 0 := by
    have hscale := tsum_mul_right (f := fun n : ℕ => d n * (n+1:ℝ) * (x⁻¹)^n) (a := x⁻¹)
    have hzero : (∑' n : ℕ, d n * (n+1:ℝ) * (x⁻¹)^n) * x⁻¹ = 0 := by
      rw [← hscale]
      convert hweight using 1
      congr 1
      ext n
      rw [pow_succ]
      ring
    exact (mul_eq_zero.mp hzero).resolve_right (inv_ne_zero hx0.ne')
  refine ⟨hval, ?_⟩
  have hderiv := (hasDerivAt_digit_series hr0 hr1 hd).const_sub 1
  simpa only [digitFunction, hdsum, neg_zero] using hderiv


/-- Positive controlled returns imply a restricted-series double zero. The
return lengths can be unbounded: all intermediate states share the supplied
coordinate bound. The digit alphabet is retained in the conclusion. -/
theorem positive_returns_give_double_zero {x : ℝ} (hx : 1 < x)
    (A : Set ℝ) {H B : ℝ} (hA : ∀ d ∈ A, |d| ≤ H)
    (Q : (ℝ × ℝ) → Prop)
    (hQB : ∀ s, Q s → |s.1| ≤ B ∧ |s.2| ≤ B)
    (hreturn : ∀ s, Q s → ∃ (d : A) (ds : List A),
      InvariantOrbits.BoundedReturn
        (fun d : A => InvariantOrbits.realStep x d.val)
        (fun t => |t.1| ≤ B ∧ |t.2| ≤ B) Q (d :: ds) s)
    (hstart : Q (1,1)) :
    ∃ d : ℕ → ℝ, (∀ n, d n ∈ A) ∧
      digitFunction d x⁻¹ = 0 ∧ HasDerivAt (digitFunction d) 0 x⁻¹ := by
  obtain ⟨states, digits, hzero, hbound, hadmissible, hstep⟩ :=
    InvariantOrbits.exists_real_orbit_of_bounded_returns x A
      (fun t => |t.1| ≤ B ∧ |t.2| ≤ B) Q hQB hreturn (1,1) hstart
  have hP (n : ℕ) : (states (n+1)).1 = x * (states n).1 - digits n := by
    simpa only [InvariantOrbits.realStep] using congrArg Prod.fst (hstep n)
  have hV (n : ℕ) : (states (n+1)).2 = x * (states n).2 + (states (n+1)).1 := by
    have hv := congrArg Prod.snd (hstep n)
    dsimp only [InvariantOrbits.realStep] at hv
    rw [hP n]
    linarith
  have horbit : JetOrbit x digits (fun n => (states n).1) (fun n => (states n).2) :=
    ⟨hP, hV⟩
  refine ⟨digits, hadmissible, ?_⟩
  apply bounded_jet_double_zero hx horbit
    (fun n => (hbound n).1) (fun n => (hbound n).2)
    (fun n => hA (digits n) (hadmissible n))
  · exact congrArg Prod.fst hzero
  · exact congrArg Prod.snd hzero
/-- A finite controlled entry followed by arbitrary positive controlled
returns gives a restricted-series double zero. This includes the paper's
initial-word entry before the recurrent rectangle. -/
theorem finite_entry_and_returns_give_double_zero {x : ℝ} (hx : 1 < x)
    (A : Set ℝ) {H B : ℝ} (hA : ∀ d ∈ A, |d| ≤ H)
    (Q : (ℝ × ℝ) → Prop)
    (hQB : ∀ s, Q s → |s.1| ≤ B ∧ |s.2| ≤ B)
    (hreturn : ∀ s, Q s → ∃ (d : A) (ds : List A),
      InvariantOrbits.BoundedReturn
        (fun d : A => InvariantOrbits.realStep x d.val)
        (fun t => |t.1| ≤ B ∧ |t.2| ≤ B) Q (d :: ds) s)
    (hentry : ∃ ds : List A, InvariantOrbits.BoundedReturn
      (fun d : A => InvariantOrbits.realStep x d.val)
      (fun t => |t.1| ≤ B ∧ |t.2| ≤ B) Q ds (1,1)) :
    ∃ d : ℕ → ℝ, (∀ n, d n ∈ A) ∧
      digitFunction d x⁻¹ = 0 ∧ HasDerivAt (digitFunction d) 0 x⁻¹ := by
  obtain ⟨states, digits, hzero, hbound, hadmissible, hstep⟩ :=
    InvariantOrbits.exists_real_orbit_of_bounded_entry_and_returns x A
      (fun t => |t.1| ≤ B ∧ |t.2| ≤ B) Q hQB hreturn (1,1) hentry
  have hP (n : ℕ) : (states (n+1)).1 = x * (states n).1 - digits n := by
    simpa only [InvariantOrbits.realStep] using congrArg Prod.fst (hstep n)
  have hV (n : ℕ) : (states (n+1)).2 = x * (states n).2 + (states (n+1)).1 := by
    have hv := congrArg Prod.snd (hstep n)
    dsimp only [InvariantOrbits.realStep] at hv
    rw [hP n]
    linarith
  have horbit : JetOrbit x digits (fun n => (states n).1) (fun n => (states n).2) :=
    ⟨hP, hV⟩
  refine ⟨digits, hadmissible, ?_⟩
  apply bounded_jet_double_zero hx horbit
    (fun n => (hbound n).1) (fun n => (hbound n).2)
    (fun n => hA (digits n) (hadmissible n))
  · exact congrArg Prod.fst hzero
  · exact congrArg Prod.snd hzero


/-- Complex termwise differentiation on the whole open unit disk, obtained
from summable derivative bounds on a larger complex ball. -/
theorem hasDerivAt_complex_digit_series {z : ℂ} (hz : ‖z‖ < 1)
    {d : ℕ → ℝ} {H : ℝ} (hd : ∀ n, |d n| ≤ H) :
    HasDerivAt (fun w : ℂ => ∑' n : ℕ, (d n : ℂ) * w^(n+1))
      (∑' n : ℕ, (d n : ℂ) * (n+1 : ℂ) * z^n) z := by
  let R : ℝ := (‖z‖+1)/2
  have hR0 : 0 < R := by dsimp [R]; nlinarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hzR : ‖z‖ < R := by dsimp [R]; linarith
  have hRnorm : ‖R‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hR0] using hR1
  have hs : Summable (fun n : ℕ => R^n) := summable_geometric_of_norm_lt_one hRnorm
  have hns : Summable (fun n : ℕ => (n:ℝ) * R^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hRnorm
  have hbound : Summable (fun n : ℕ => H * (n+1 : ℝ) * R^n) := by
    convert (hns.add hs).mul_left H using 1
    ext n
    ring
  apply hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℕ => fun w : ℂ => (d n : ℂ) * w^(n+1))
    (g' := fun n : ℕ => fun w : ℂ => (d n : ℂ) * (n+1 : ℂ) * w^n)
    (t := Metric.ball (0:ℂ) R) (y₀ := 0) hbound Metric.isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected
  · intro n w _hw
    simpa only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_assoc] using
      (hasDerivAt_pow (n+1) w).const_mul (d n : ℂ)
  · intro n w hw
    have hwR : ‖w‖ ≤ R := (by simpa using hw : ‖w‖ < R).le
    have hn : (0:ℝ) ≤ n+1 := by positivity
    have hnC : ‖(n+1:ℂ)‖ = (n+1:ℝ) := by
      norm_cast
    calc
      ‖(d n : ℂ) * (n+1:ℂ) * w^n‖ = |d n| * (n+1:ℝ) * ‖w‖^n := by
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hnC]
      _ ≤ H * (n+1:ℝ) * R^n :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hd n) hn)
          (pow_le_pow_left₀ (norm_nonneg w) hwR n)
          (pow_nonneg (norm_nonneg w) n)
          (mul_nonneg ((abs_nonneg (d n)).trans (hd n)) hn)
  · simpa using hR0
  · simpa using (summable_zero : Summable (fun _ : ℕ => (0 : ℂ)))
  · simpa using hzR

/-- The complex restricted power series with the orbit's real digits. -/
def complexDigitFunction (d : ℕ → ℝ) (z : ℂ) : ℂ :=
  1 - ∑' n : ℕ, (d n : ℂ) * z^(n+1)

/-- Evaluation on the real axis agrees with the real digit function. -/
theorem complexDigitFunction_ofReal (d : ℕ → ℝ) (r : ℝ) :
    complexDigitFunction d (r : ℂ) = (digitFunction d r : ℂ) := by
  simp only [complexDigitFunction, digitFunction, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow]

/-- A real double zero of a bounded-coefficient power series is a complex
double zero of the same series. This theorem includes the convergence and
termwise differentiation bridge, rather than assuming holomorphy. -/
theorem real_double_zero_is_complex {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {d : ℕ → ℝ} {H : ℝ} (hd : ∀ n, |d n| ≤ H)
    (hval : digitFunction d r = 0) (hder : HasDerivAt (digitFunction d) 0 r) :
    complexDigitFunction d r = 0 ∧ HasDerivAt (complexDigitFunction d) 0 r := by
  have hD : (∑' n : ℕ, d n * (n+1:ℝ) * r^n) = 0 := by
    have hactual := (hasDerivAt_digit_series hr0 hr1 hd).const_sub 1
    have heq := hactual.unique hder
    exact neg_eq_zero.mp heq
  have hDC : (∑' n : ℕ, (d n : ℂ) * (n+1:ℂ) * r^n) = 0 := by
    have hcast := congrArg (fun t : ℝ => (t:ℂ)) hD
    simpa only [Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_zero] using hcast
  have hrnorm : ‖r‖ < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hcnorm : ‖(r:ℂ)‖ < 1 := by simpa using hrnorm
  constructor
  · rw [complexDigitFunction_ofReal, hval, Complex.ofReal_zero]
  · have hcomplex := (hasDerivAt_complex_digit_series hcnorm hd).const_sub 1
    simpa only [complexDigitFunction, hDC, neg_zero] using hcomplex

/-- A bounded jet starting at `(1,1)` gives a genuine complex double zero. -/
theorem bounded_jet_complex_double_zero {x : ℝ} (hx : 1 < x)
    {d P V : ℕ → ℝ} {B H : ℝ} (horbit : JetOrbit x d P V)
    (hP : ∀ n, |P n| ≤ B) (hV : ∀ n, |V n| ≤ B)
    (hd : ∀ n, |d n| ≤ H) (hP0 : P 0 = 1) (hV0 : V 0 = 1) :
    complexDigitFunction d (x⁻¹ : ℝ) = 0 ∧
      HasDerivAt (complexDigitFunction d) 0 (x⁻¹ : ℝ) := by
  obtain ⟨hval, hder⟩ := bounded_jet_double_zero hx horbit hP hV hd hP0 hV0
  exact real_double_zero_is_complex (inv_nonneg.mpr (by linarith))
    (inv_lt_one_of_one_lt₀ hx) hd hval hder

/-- The complete formal return-to-series bridge: a finite entry and variable
positive bounded returns construct admissible digits whose complex restricted
power series has a double zero at the reciprocal parameter. -/
theorem finite_entry_and_returns_give_complex_double_zero {x : ℝ} (hx : 1 < x)
    (A : Set ℝ) {H B : ℝ} (hA : ∀ d ∈ A, |d| ≤ H)
    (Q : (ℝ × ℝ) → Prop)
    (hQB : ∀ s, Q s → |s.1| ≤ B ∧ |s.2| ≤ B)
    (hreturn : ∀ s, Q s → ∃ (d : A) (ds : List A),
      InvariantOrbits.BoundedReturn
        (fun d : A => InvariantOrbits.realStep x d.val)
        (fun t => |t.1| ≤ B ∧ |t.2| ≤ B) Q (d :: ds) s)
    (hentry : ∃ ds : List A, InvariantOrbits.BoundedReturn
      (fun d : A => InvariantOrbits.realStep x d.val)
      (fun t => |t.1| ≤ B ∧ |t.2| ≤ B) Q ds (1,1)) :
    ∃ d : ℕ → ℝ, (∀ n, d n ∈ A) ∧
      complexDigitFunction d (x⁻¹ : ℝ) = 0 ∧
      HasDerivAt (complexDigitFunction d) 0 (x⁻¹ : ℝ) := by
  obtain ⟨d, hadmissible, hval, hder⟩ :=
    finite_entry_and_returns_give_double_zero hx A hA Q hQB hreturn hentry
  refine ⟨d, hadmissible, ?_⟩
  exact real_double_zero_is_complex (inv_nonneg.mpr (by linarith))
    (inv_lt_one_of_one_lt₀ hx) (fun n => hA (d n) (hadmissible n)) hval hder


end ArithmeticTopology.Continuation

#print axioms ArithmeticTopology.Continuation.finite_value_tail
#print axioms ArithmeticTopology.Continuation.finite_weighted_tail
#print axioms ArithmeticTopology.Continuation.bounded_mul_null
#print axioms ArithmeticTopology.Continuation.bounded_geometric_tail
#print axioms ArithmeticTopology.Continuation.bounded_weighted_geometric_tail

#print axioms ArithmeticTopology.Continuation.bounded_product_abs_summable

#print axioms ArithmeticTopology.Continuation.digit_series_abs_summable

#print axioms ArithmeticTopology.Continuation.weighted_digit_series_abs_summable

#print axioms ArithmeticTopology.Continuation.bounded_jet_hasSums

#print axioms ArithmeticTopology.Continuation.unit_start_zero_and_weighted_derivative

#print axioms ArithmeticTopology.Continuation.hasDerivAt_digit_series

#print axioms ArithmeticTopology.Continuation.bounded_jet_double_zero

#print axioms ArithmeticTopology.Continuation.positive_returns_give_double_zero

#print axioms ArithmeticTopology.Continuation.finite_entry_and_returns_give_double_zero

#print axioms ArithmeticTopology.Continuation.hasDerivAt_complex_digit_series

#print axioms ArithmeticTopology.Continuation.complexDigitFunction_ofReal

#print axioms ArithmeticTopology.Continuation.bounded_jet_complex_double_zero

#print axioms ArithmeticTopology.Continuation.real_double_zero_is_complex

#print axioms ArithmeticTopology.Continuation.finite_entry_and_returns_give_complex_double_zero
