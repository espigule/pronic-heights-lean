import ArithmeticTopology.Annulus
import ArithmeticTopology.Continuation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.GeomSum

/-! Nonreal accumulation of actual bounded-height roots forces a double zero
of an actual normalized bounded-integer power series. The diagonal divided
difference is controlled uniformly over the compact finite-alphabet space. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace ArithmeticTopology.RealAccumulation
open MonicRootSeries

/-- Polynomial divided difference, with its removable real-axis singularity
already filled in algebraically. -/
def powerSecant (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n+1), z^k * (conj z)^(n-k)

theorem powerSecant_continuous (n : ℕ) : Continuous (powerSecant n) := by
  unfold powerSecant
  have hc : Continuous (fun z : ℂ => conj z) := Complex.continuous_conj
  fun_prop

theorem powerSecant_mul_sub (n : ℕ) (z : ℂ) :
    powerSecant n z * (z-conj z) = z^(n+1) - (conj z)^(n+1) := by
  simpa only [powerSecant, Nat.add_sub_cancel] using geom_sum₂_mul z (conj z) (n+1)

theorem powerSecant_norm_le (n : ℕ) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖powerSecant n z‖ ≤ (n+1 : ℝ)*r^n := by
  have hterm (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      ‖z^k*(conj z)^(n-k)‖ ≤ r^n := by
    have hk' : k ≤ n := by simpa using (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    rw [norm_mul, norm_pow, norm_pow, Complex.norm_conj]
    calc
      ‖z‖^k * ‖z‖^(n-k) = ‖z‖^n := by rw [← pow_add, Nat.add_sub_of_le hk']
      _ ≤ r^n := pow_le_pow_left₀ (norm_nonneg z) hz n
  calc
    ‖powerSecant n z‖ ≤ ∑ k ∈ Finset.range (n+1), ‖z^k*(conj z)^(n-k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range (n+1), r^n := Finset.sum_le_sum hterm
    _ = (n+1 : ℝ)*r^n := by simp

/-- On the real axis, the divided difference is the ordinary derivative
coefficient, including its factor n+1. -/
theorem powerSecant_ofReal (n : ℕ) (r : ℝ) :
    powerSecant n (r : ℂ) = (n+1 : ℂ)*(r : ℂ)^n := by
  unfold powerSecant
  simp only [Complex.conj_ofReal]
  have ht : ∀ k ∈ Finset.range (n+1), (r : ℂ)^k*(r : ℂ)^(n-k) = (r : ℂ)^n := by
    intro k hk
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  rw [Finset.sum_congr rfl ht]
  simp

/-- The conjugate secant sum for an actual integer digit sequence. -/
def secantSeries (d : ℕ → ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (d n : ℂ)*powerSecant n z

private theorem weighted_majorant_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (H : ℝ) :
    Summable (fun n : ℕ => H*(n+1 : ℝ)*r^n) := by
  have hs := summable_geometric_of_lt_one hr0 hr1
  have hn : Summable (fun n : ℕ => (n : ℝ)*r^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  convert (hn.add hs).mul_left H using 1
  ext n
  ring

private theorem secant_term_bound {h : ℤ} (hh : 0 ≤ h) {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) {r : ℝ} {z : ℂ} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖(d n : ℂ)*powerSecant n z‖ ≤ (h : ℝ)*(n+1 : ℝ)*r^n := by
  have hb : ‖(d n : ℂ)‖ ≤ (h : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast hd n
  rw [norm_mul, mul_assoc]
  exact mul_le_mul hb (powerSecant_norm_le n hz) (norm_nonneg _)
    (by exact_mod_cast hh)

theorem secantSeries_summable {h : ℤ} (hh : 0 ≤ h) {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => (d n : ℂ)*powerSecant n z) :=
  Summable.of_norm_bounded (g := _) (weighted_majorant_summable (norm_nonneg z) hz (h : ℝ))
    (secant_term_bound hh hd le_rfl)

/-- Joint continuity survives the diagonal because n r^n is summable. -/
theorem secantSeries_joint_continuous {h : ℤ} (hh : 0 ≤ h) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun x : DigitSpace h × closedBall (0 : ℂ) r =>
      secantSeries (fun n => (x.1 n).val) x.2.val) := by
  refine continuous_tsum (u := fun n : ℕ => (h : ℝ)*(n+1 : ℝ)*r^n) ?_
    (weighted_majorant_summable hr0 hr1 (h : ℝ)) ?_
  · intro n
    have hd : Continuous (fun x : DigitSpace h × closedBall (0 : ℂ) r =>
        ((x.1 n).val : ℂ)) :=
      (continuous_of_discreteTopology : Continuous (fun a : ℤ => (a : ℂ))).comp
        (continuous_subtypeVal.comp ((continuous_apply n).comp continuous_fst))
    exact hd.mul ((powerSecant_continuous n).comp (continuous_subtypeVal.comp continuous_snd))
  · intro n x
    exact secant_term_bound hh (fun k => digit_abs_le (x.1 k))
      (by simpa only [mem_closedBall, dist_zero_right] using x.2.property) n

/-- Conjugating an integer-coefficient series conjugates its value. -/
theorem integerDigitFunction_conj (d : ℕ → ℤ) (z : ℂ) :
    RootSeries.integerDigitFunction d (conj z) = conj (RootSeries.integerDigitFunction d z) := by
  simp [RootSeries.integerDigitFunction, Complex.conj_tsum]

/-- The conjugate secant vanishes at every nonreal zero. This is deduced
from the two actual conjugate zeros, not assumed as a derivative condition. -/
theorem secantSeries_zero_of_nonreal_zero {h : ℤ} {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) {z : ℂ} (hz : ‖z‖ < 1) (him : z.im ≠ 0)
    (hzero : RootSeries.integerDigitFunction d z = 0) : secantSeries d z = 0 := by
  have hconj : RootSeries.integerDigitFunction d (conj z) = 0 := by
    rw [integerDigitFunction_conj, hzero, map_zero]
  have hs := bounded_terms_summable d hd hz
  have hcs := bounded_terms_summable d hd (by simpa using hz : ‖conj z‖ < 1)
  have he : secantSeries d z * (z-conj z) =
      (∑' n : ℕ, (d n : ℂ)*z^(n+1)) - ∑' n : ℕ, (d n : ℂ)*(conj z)^(n+1) := by
    rw [secantSeries, ← tsum_mul_right, ← hs.tsum_sub hcs]
    apply tsum_congr
    intro n
    rw [mul_assoc, powerSecant_mul_sub]
    ring
  have hv : (∑' n : ℕ, (d n : ℂ)*z^(n+1)) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hcv : (∑' n : ℕ, (d n : ℂ)*(conj z)^(n+1)) = 1 :=
    (sub_eq_zero.mp hconj).symm
  rw [hv,hcv,sub_self] at he
  apply (mul_eq_zero.mp he).resolve_right
  intro hsub
  have hc : conj z = z := (sub_eq_zero.mp hsub).symm
  exact him (Complex.conj_eq_iff_im.mp hc)

/-- Compact projection preserves both the value and the filled-in secant
zero equations for actual bounded integer digits. -/
theorem isClosed_secant_zero_witnesses {h : ℤ} (hh : 0 ≤ h) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsClosed {z : ℂ | ‖z‖ ≤ r ∧ ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      RootSeries.integerDigitFunction d z = 0 ∧ secantSeries d z = 0} := by
  let : CompactSpace (closedBall (0 : ℂ) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  have hc : IsCompact {x : DigitSpace h × closedBall (0 : ℂ) r |
      diskSeries h r x = 0 ∧ secantSeries (fun n => (x.1 n).val) x.2.val = 0} :=
    ((isClosed_eq (diskSeries_continuous hh hr0 hr1) continuous_const).inter
      (isClosed_eq (secantSeries_joint_continuous hh hr0 hr1) continuous_const)).isCompact
  have hi := hc.image (continuous_subtypeVal.comp continuous_snd)
  have heq : (fun x : DigitSpace h × closedBall (0 : ℂ) r => x.2.val) ''
      {x | diskSeries h r x = 0 ∧ secantSeries (fun n => (x.1 n).val) x.2.val = 0} =
      {z : ℂ | ‖z‖ ≤ r ∧ ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
        RootSeries.integerDigitFunction d z = 0 ∧ secantSeries d z = 0} := by
    ext z
    constructor
    · rintro ⟨⟨d,w⟩,hw,rfl⟩
      exact ⟨by simpa only [mem_closedBall, dist_zero_right] using w.property,(fun n => (d n).val),
        (fun n => digit_abs_le (d n)),hw⟩
    · rintro ⟨hz,d,hd,hzero,hsecant⟩
      let ds : DigitSpace h := fun n => ⟨d n,abs_le.mp (hd n)⟩
      exact ⟨(ds,⟨z,by simpa using hz⟩),⟨hzero,hsecant⟩,rfl⟩
  change IsCompact ((fun x : DigitSpace h × closedBall (0 : ℂ) r => x.2.val) '' _) at hi
  rw [heq] at hi
  exact hi.isClosed

/-- A real vanishing secant is a genuine complex double-zero derivative. -/
theorem real_secant_zero_hasDerivAt_zero {h : ℤ} {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) {r : ℝ} (hr : |r| < 1)
    (hs : secantSeries d (r : ℂ) = 0) :
    HasDerivAt (RootSeries.integerDigitFunction d) 0 (r : ℂ) := by
  have hsum : (∑' n : ℕ, (d n : ℂ)*(n+1 : ℂ)*(r : ℂ)^n) = 0 := by
    rw [← hs]
    unfold secantSeries
    apply tsum_congr
    intro n
    rw [powerSecant_ofReal]
    ring
  have hdR : ∀ n, |(d n : ℝ)| ≤ (h : ℝ) := by intro n; exact_mod_cast hd n
  have hdiff := (Continuation.hasDerivAt_complex_digit_series
    (by simpa using hr : ‖(r : ℂ)‖ < 1) hdR).const_sub 1
  simp only [Complex.ofReal_intCast, hsum, neg_zero] at hdiff
  exact hdiff

/-- Compactness carries the actual two-conjugate-zero relation to every
exterior point of the actual nonreal-root closure. -/
theorem exterior_core_has_secant_zero {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (hc : 1 < ‖c‖) (hcore : c ∈ coreClosure (h : ℤ)) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
      RootSeries.integerDigitFunction d c⁻¹ = 0 ∧ secantSeries d c⁻¹ = 0 := by
  have hc0 : c ≠ 0 := by intro he; norm_num [he] at hc
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  let r : ℝ := (‖c⁻¹‖+1)/2
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖c⁻¹‖ < r := by dsimp [r]; linarith
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hlocal : c ∈ closure (nonrealRootSet (h : ℤ) ∩ {w : ℂ | 1 < ‖w‖}) :=
    hopen.closure_inter ⟨hcore,hc⟩
  have himage := mem_closure_image (continuousAt_inv₀ hc0) hlocal
  have hin : c⁻¹ ∈ closure
      ((Inv.inv '' (nonrealRootSet (h : ℤ) ∩ {w : ℂ | 1 < ‖w‖})) ∩ ball (0 : ℂ) r) :=
    isOpen_ball.closure_inter ⟨himage,by simpa only [mem_ball,dist_zero_right] using hzr⟩
  have hsub : (Inv.inv '' (nonrealRootSet (h : ℤ) ∩ {w : ℂ | 1 < ‖w‖})) ∩
      ball (0 : ℂ) r ⊆
      {z : ℂ | ‖z‖ ≤ r ∧ ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
        RootSeries.integerDigitFunction d z = 0 ∧ secantSeries d z = 0} := by
    rintro _ ⟨⟨w,⟨hw,hwext⟩,rfl⟩,hwball⟩
    obtain ⟨d,hd,hsum⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hh hwext).mp
      (subset_closure hw.1)
    have hwzero : RootSeries.integerDigitFunction d w⁻¹ = 0 := by
      simp only [RootSeries.integerDigitFunction,hsum.tsum_eq,sub_self]
    have hwnorm : ‖w⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hwext
    exact ⟨le_of_lt (by simpa only [mem_ball,dist_zero_right] using hwball),d,hd,hwzero,
      secantSeries_zero_of_nonreal_zero hd hwnorm (reciprocal_nonreal hw.2) hwzero⟩
  have hclosed := isClosed_secant_zero_witnesses (by positivity : (0 : ℤ) ≤ h) hr0 hr1
  exact ((hclosed.closure_subset_iff.mpr hsub) hin).2

/-- Actual accumulation of nonreal bounded-height integer polynomial roots
at a real exterior point forces an actual normalized integer-series double
zero at the reciprocal parameter. -/
theorem real_core_has_double_zero {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hx : 1 < |x|) (hcore : (x : ℂ) ∈ coreClosure (h : ℤ)) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
      RootSeries.integerDigitFunction d ((x⁻¹ : ℝ) : ℂ) = 0 ∧
      HasDerivAt (RootSeries.integerDigitFunction d) 0 ((x⁻¹ : ℝ) : ℂ) := by
  obtain ⟨d,hd,hzero,hsecant⟩ := exterior_core_has_secant_zero hh (by simpa using hx) hcore
  refine ⟨d,hd,?_,?_⟩
  · simpa only [Complex.ofReal_inv] using hzero
  · apply real_secant_zero_hasDerivAt_zero hd
    · rw [abs_inv]
      exact inv_lt_one_of_one_lt₀ hx
    · simpa only [Complex.ofReal_inv] using hsecant

/-- Real value and weighted derivative equations for the same digit witness.
The powers retain the sign of the real parameter. -/
theorem real_zero_secant_hasSum {h : ℤ} (hh : 0 ≤ h) {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) {r : ℝ} (hr : |r| < 1)
    (hzero : RootSeries.integerDigitFunction d (r : ℂ) = 0)
    (hsecant : secantSeries d (r : ℂ) = 0) :
    HasSum (fun n : ℕ => (d n : ℝ)*r^(n+1)) 1 ∧
      HasSum (fun n : ℕ => (n+1 : ℝ)*(d n : ℝ)*r^(n+1)) 0 := by
  have hz : ‖(r : ℂ)‖ < 1 := by simpa using hr
  have hv : HasSum (fun n : ℕ => (d n : ℂ)*(r : ℂ)^(n+1)) 1 := by
    convert (bounded_terms_summable d hd hz).hasSum using 1
    exact (sub_eq_zero.mp hzero)
  have hvR : HasSum (fun n : ℕ => (d n : ℝ)*r^(n+1)) 1 := by
    apply Complex.hasSum_ofReal.mp
    simpa only [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_pow,
      Complex.ofReal_one] using hv
  have hs : HasSum (fun n : ℕ => (d n : ℂ)*(n+1 : ℂ)*(r : ℂ)^n) 0 := by
    have hs' := (secantSeries_summable hh hd hz).hasSum
    rw [show (∑' n : ℕ, (d n : ℂ)*powerSecant n (r : ℂ)) = 0 from hsecant] at hs'
    simpa only [powerSecant_ofReal,mul_assoc] using hs'
  have hsR : HasSum (fun n : ℕ => (d n : ℝ)*(n+1 : ℝ)*r^n) 0 := by
    apply Complex.hasSum_ofReal.mp
    simpa only [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_pow,
      Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_zero] using hs
  refine ⟨hvR,?_⟩
  convert hsR.mul_right r using 1
  · ext n
    rw [pow_succ]
    ring
  · simp

/-- The actual real core supplies a single bounded integer digit sequence
satisfying both absolutely convergent real equations used by endpoint bounds. -/
theorem real_core_has_value_and_weighted_sums {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hx : 1 < |x|) (hcore : (x : ℂ) ∈ coreClosure (h : ℤ)) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
      HasSum (fun n : ℕ => (d n : ℝ)*(x⁻¹)^(n+1)) 1 ∧
      HasSum (fun n : ℕ => (n+1 : ℝ)*(d n : ℝ)*(x⁻¹)^(n+1)) 0 := by
  obtain ⟨d,hd,hzero,hsecant⟩ := exterior_core_has_secant_zero hh (by simpa using hx) hcore
  refine ⟨d,hd,real_zero_secant_hasSum (by positivity) hd ?_ ?_ ?_⟩
  · rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hx
  · simpa only [Complex.ofReal_inv] using hzero
  · simpa only [Complex.ofReal_inv] using hsecant

end ArithmeticTopology.RealAccumulation
