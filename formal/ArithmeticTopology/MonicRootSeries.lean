import ArithmeticTopology.MonicPolynomialDigits
import Mathlib.Topology.Order.Compact

/-!
# Compactness of normalized bounded integer series

The alphabet consists of actual integers in the finite interval `[-h,h]`.
Its full product is compact. Geometric domination gives jointly continuous
series evaluation on every smaller closed disk, so projecting its zero locus
is a closed operation. This supplies the exterior monic converse.
-/

noncomputable section
open Filter Set Metric Polynomial Finset
open scoped Topology

namespace ArithmeticTopology.MonicRootSeries

/-- The actual finite integer coefficient alphabet. -/
abbrev Digit (h : ℤ) := Set.Icc (-h) h

/-- The complete compact space of bounded integer coefficient sequences. -/
abbrev DigitSpace (h : ℤ) := ℕ → Digit h

/-- Evaluation of a bounded digit sequence on a fixed smaller closed disk. -/
def diskSeries (h : ℤ) (r : ℝ)
    (x : DigitSpace h × closedBall (0 : ℂ) r) : ℂ :=
  1 - ∑' n : ℕ, ((x.1 n).val : ℂ) * x.2.val ^ (n+1)

theorem digit_abs_le {h : ℤ} (d : Digit h) : |d.val| ≤ h :=
  abs_le.mpr d.property

/-- Each coefficient belongs to a finite alphabet of actual integers. -/
theorem digit_finite (h : ℤ) : Finite (Digit h) := inferInstance

theorem digitSpace_compact (h : ℤ) : CompactSpace (DigitSpace h) := inferInstance

theorem bounded_terms_summable {h : ℤ} (d : ℕ → ℤ)
    (hd : ∀ n, |d n| ≤ h) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (d n : ℂ) * z^(n+1)) := by
  have hs : Summable (fun n : ℕ => ‖z‖^n) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  have hm : Summable (fun n : ℕ => (h : ℝ) * ‖z‖^(n+1)) := by
    simpa only [pow_succ] using (hs.mul_right ‖z‖).mul_left (h : ℝ)
  apply Summable.of_norm_bounded (fun n : ℕ => (h : ℝ) * ‖z‖^(n+1)) hm
  intro n
  rw [norm_mul, Complex.norm_intCast, norm_pow]
  have hn : |(d n : ℝ)| ≤ (h : ℝ) := by exact_mod_cast hd n
  exact mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg z) _)

theorem diskSeries_continuous {h : ℤ} (hh : 0 ≤ h) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Continuous (diskSeries h r) := by
  have hs : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr0 hr1
  have hm : Summable (fun n : ℕ => (h : ℝ) * r^(n+1)) := by
    simpa only [pow_succ] using (hs.mul_right r).mul_left (h : ℝ)
  apply continuous_const.sub
  refine continuous_tsum (u := fun n : ℕ => (h : ℝ) * r^(n+1)) ?_ hm ?_
  · intro n
    have hc : Continuous (fun x : DigitSpace h × closedBall (0 : ℂ) r =>
        ((x.1 n).val : ℂ)) :=
      (continuous_of_discreteTopology : Continuous (fun a : ℤ => (a : ℂ))).comp
        (continuous_subtype_val.comp ((continuous_apply n).comp continuous_fst))
    exact hc.mul ((continuous_subtype_val.comp continuous_snd).pow _)
  · intro n x
    have hzr : ‖x.2.val‖ ≤ r := by simpa only [mem_closedBall, dist_zero_right] using x.2.property
    have hdR : |((x.1 n).val : ℝ)| ≤ (h : ℝ) := by
      exact_mod_cast digit_abs_le (x.1 n)
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    exact mul_le_mul hdR (pow_le_pow_left₀ (norm_nonneg _) hzr _)
      (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast hh)

/-- Uniform approximation holds simultaneously for every bounded digit
sequence and every point of a smaller closed disk. In particular the
convergence is locally uniform in the complex variable. -/
theorem diskSeries_truncations_tendstoUniformly {h : ℤ} (hh : 0 ≤ h) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformly
      (fun N (x : DigitSpace h × closedBall (0 : ℂ) r) =>
        (RootSeries.truncation (fun n => (x.1 n).val) N).eval₂ (Int.castRingHom ℂ) x.2.val)
      (diskSeries h r) atTop := by
  have hs : Summable (fun n : ℕ => r^n) := summable_geometric_of_lt_one hr0 hr1
  have hm : Summable (fun n : ℕ => (h : ℝ) * r^(n+1)) := by
    simpa only [pow_succ] using (hs.mul_right r).mul_left (h : ℝ)
  have hb : ∀ n (x : DigitSpace h × closedBall (0 : ℂ) r),
      ‖((x.1 n).val : ℂ) * x.2.val^(n+1)‖ ≤ (h : ℝ) * r^(n+1) := by
    intro n x
    have hzr : ‖x.2.val‖ ≤ r := by
      simpa only [mem_closedBall, dist_zero_right] using x.2.property
    have hdR : |((x.1 n).val : ℝ)| ≤ (h : ℝ) := by
      exact_mod_cast digit_abs_le (x.1 n)
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    exact mul_le_mul hdR (pow_le_pow_left₀ (norm_nonneg _) hzr _)
      (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast hh)
  have hu := tendstoUniformly_tsum_nat hm hb
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu ε hε] with N hN x
  simpa [RootSeries.truncation_eval, diskSeries, dist_eq_norm,
    sub_sub_sub_cancel_left, norm_sub_rev] using hN x

/-- Normalized-series zero loci are closed after restricting to any closed
subdisk of the open unit disk. Both the digit bound and the zero equation
survive taking limits. -/
theorem isClosed_bounded_series_zeros {h : ℤ} (hh : 0 ≤ h) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsClosed {z : ℂ | ‖z‖ ≤ r ∧ ∃ d : ℕ → ℤ,
      (∀ n, |d n| ≤ h) ∧ RootSeries.integerDigitFunction d z = 0} := by
  letI : CompactSpace (closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  have hc : IsCompact {x : DigitSpace h × closedBall (0 : ℂ) r |
      diskSeries h r x = 0} :=
    (isClosed_eq (diskSeries_continuous hh hr0 hr1) continuous_const).isCompact
  have hi := hc.image (continuous_subtype_val.comp continuous_snd)
  have heq : (fun x : DigitSpace h × closedBall (0 : ℂ) r => x.2.val) ''
      {x | diskSeries h r x = 0} =
      {z : ℂ | ‖z‖ ≤ r ∧ ∃ d : ℕ → ℤ,
        (∀ n, |d n| ≤ h) ∧ RootSeries.integerDigitFunction d z = 0} := by
    ext z
    constructor
    · rintro ⟨⟨d, w⟩, hw, rfl⟩
      exact ⟨by simpa only [mem_closedBall, dist_zero_right] using w.property, (fun n => (d n).val),
        (fun n => digit_abs_le (d n)), hw⟩
    · rintro ⟨hz, d, hd, hzero⟩
      let ds : DigitSpace h := fun n => ⟨d n, abs_le.mp (hd n)⟩
      exact ⟨(ds, ⟨z, by simpa using hz⟩), hzero, rfl⟩
  change IsCompact ((fun x : DigitSpace h × closedBall (0 : ℂ) r => x.2.val) ''
    {x | diskSeries h r x = 0}) at hi
  rw [heq] at hi
  exact hi.isClosed

/-- Every exterior limit of actual monic bounded-height integer roots has a
normalized bounded integer series in the reciprocal coordinate. -/
theorem exterior_monicRootClosure_hasSum_digits {h : ℤ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) (hroot : c ∈ MonicApproximation.monicRootClosure h) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  have hc0 : c ≠ 0 := by intro hz; norm_num [hz] at hc
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  let r : ℝ := (‖c⁻¹‖ + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖c⁻¹‖ < r := by dsimp [r]; linarith
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hlocal : c ∈ closure (MonicApproximation.monicRootSet h ∩ {w : ℂ | 1 < ‖w‖}) :=
    hopen.closure_inter ⟨hroot, hc⟩
  have himage := mem_closure_image (continuousAt_inv₀ hc0) hlocal
  have hin : c⁻¹ ∈ closure
      ((Inv.inv '' (MonicApproximation.monicRootSet h ∩ {w : ℂ | 1 < ‖w‖})) ∩
        ball (0 : ℂ) r) :=
    isOpen_ball.closure_inter ⟨himage, by simpa only [mem_ball, dist_zero_right] using hzr⟩
  have hsub : (Inv.inv '' (MonicApproximation.monicRootSet h ∩ {w : ℂ | 1 < ‖w‖})) ∩
      ball (0 : ℂ) r ⊆
      {z : ℂ | ‖z‖ ≤ r ∧ ∃ d : ℕ → ℤ,
        (∀ n, |d n| ≤ h) ∧ RootSeries.integerDigitFunction d z = 0} := by
    rintro _ ⟨⟨w, ⟨hw, hwext⟩, rfl⟩, hwball⟩
    have hw0 : w ≠ 0 := by intro hwz; norm_num [hwz] at hwext
    obtain ⟨d, hd, hsum⟩ := MonicApproximation.monicRootSet_hasSum_digits hw hw0
    refine ⟨?_, d, hd, ?_⟩
    · exact le_of_lt (by simpa only [mem_ball, dist_zero_right] using hwball)
    · simp only [RootSeries.integerDigitFunction, hsum.tsum_eq, sub_self]
  have hclosed := isClosed_bounded_series_zeros (show 0 ≤ h by omega) hr0 hr1
  obtain ⟨_, d, hd, hzero⟩ := (hclosed.closure_subset_iff.mpr hsub) hin
  refine ⟨d, hd, ?_⟩
  have hs := (bounded_terms_summable d hd hz).hasSum
  have ht : (∑' n : ℕ, (d n : ℂ) * (c⁻¹)^(n+1)) = 1 :=
    (sub_eq_zero.mp hzero).symm
  rwa [ht] at hs

/-- Exact exterior characterization of the genuine monic root closure by
bounded integer digit series; both directions preserve the original height. -/
theorem exterior_monicRootClosure_iff_hasSum_digits {h : ℤ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) :
    c ∈ MonicApproximation.monicRootClosure h ↔
      ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
        HasSum (fun n => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  constructor
  · exact exterior_monicRootClosure_hasSum_digits hh hc
  · rintro ⟨d, hd, hsum⟩
    exact MonicApproximation.exterior_series_zero_mem_monicRootClosure hh d hd hc
      (by rw [hsum.tsum_eq]; exact sub_self _)

/-- Equivalent zero-equation form, with the constant coefficient exactly one. -/
theorem exterior_monicRootClosure_iff_normalized_series_zero {h : ℤ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) :
    c ∈ MonicApproximation.monicRootClosure h ↔
      ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
        RootSeries.integerDigitFunction d (c⁻¹) = 0 := by
  constructor
  · intro hroot
    obtain ⟨d, hd, hsum⟩ := exterior_monicRootClosure_hasSum_digits hh hc hroot
    exact ⟨d, hd, by simp only [RootSeries.integerDigitFunction, hsum.tsum_eq, sub_self]⟩
  · rintro ⟨d, hd, hzero⟩
    exact MonicApproximation.exterior_series_zero_mem_monicRootClosure hh d hd hc hzero

end ArithmeticTopology.MonicRootSeries

#print axioms ArithmeticTopology.MonicRootSeries.digit_abs_le
#print axioms ArithmeticTopology.MonicRootSeries.digit_finite
#print axioms ArithmeticTopology.MonicRootSeries.digitSpace_compact
#print axioms ArithmeticTopology.MonicRootSeries.bounded_terms_summable
#print axioms ArithmeticTopology.MonicRootSeries.diskSeries_continuous
#print axioms ArithmeticTopology.MonicRootSeries.diskSeries_truncations_tendstoUniformly
#print axioms ArithmeticTopology.MonicRootSeries.isClosed_bounded_series_zeros
#print axioms ArithmeticTopology.MonicRootSeries.exterior_monicRootClosure_hasSum_digits
#print axioms ArithmeticTopology.MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits

#print axioms ArithmeticTopology.MonicRootSeries.exterior_monicRootClosure_iff_normalized_series_zero
