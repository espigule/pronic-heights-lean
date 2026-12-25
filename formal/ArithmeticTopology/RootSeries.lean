import ArithmeticTopology.ReciprocalRoots
import ArithmeticTopology.Continuation
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.NormedSpace.FunctionSeries

/-!
# Actual bounded-height polynomial root closures from restricted power series

Polynomial approximants are constructed over the integers. Local root stability
is proved from the maximum modulus principle applied to the reciprocal, rather
than postulated as an assumption about polynomial roots.
-/

noncomputable section
open Filter Set Metric Polynomial Finset
open scoped Topology

namespace ArithmeticTopology.RootSeries

/-- A strict interior minimum of modulus forces a zero. This is the local
root-stability mechanism; the proof uses the maximum principle for `1/g`. -/
theorem exists_zero_of_center_norm_lt_boundary {g : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hg : DiffContOnCl ℂ g (ball c r))
    (hb : ∀ z ∈ sphere c r, ‖g c‖ < ‖g z‖) :
    ∃ z ∈ ball c r, g z = 0 := by
  by_contra h
  push_neg at h
  have hclosed : ∀ z ∈ closure (ball c r), g z ≠ 0 := by
    intro z hz
    rw [closure_ball c hr.ne'] at hz
    change dist z c ≤ r at hz
    rcases lt_or_eq_of_le hz with hzlt | hzeq
    · exact h z hzlt
    · have hn := hb z hzeq
      intro heq
      simp only [heq, norm_zero] at hn
      exact (not_lt_of_ge (norm_nonneg _)) hn
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_ball (x := c) (r := r)) ⟨c, mem_ball_self hr⟩ (hg.inv hclosed)
  have hw' : w ∈ sphere c r := by rwa [frontier_ball c hr.ne'] at hw
  have hle : ‖(g c)⁻¹‖ ≤ ‖(g w)⁻¹‖ :=
    hmax (subset_closure (mem_ball_self hr))
  simp only [norm_inv] at hle
  have hcpos : 0 < ‖g c‖ := norm_pos_iff.mpr (h c (mem_ball_self hr))
  have hwpos : 0 < ‖g w‖ := lt_of_le_of_lt (norm_nonneg _) (hb w hw')
  have hrev : ‖g w‖ ≤ ‖g c‖ := (inv_le_inv₀ hcpos hwpos).mp hle
  exact (not_lt_of_ge hrev) (hb w hw')

/-- Any sufficiently uniform holomorphic perturbation of an isolated zero
has a zero in the same disk. No multiplicity or zero count is assumed. -/
theorem uniform_zero_stability {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (closedBall c r)) (hfc : f c = 0)
    (hboundary : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∃ ε > 0, ∀ g : ℂ → ℂ, DiffContOnCl ℂ g (ball c r) →
      (∀ z ∈ closedBall c r, ‖g z - f z‖ < ε) →
      ∃ z ∈ ball c r, g z = 0 := by
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere c r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    ((hf.mono sphere_subset_closedBall).norm)
  have hm : 0 < ‖f w‖ := norm_pos_iff.mpr (hboundary w hw)
  refine ⟨‖f w‖ / 3, by positivity, ?_⟩
  intro g hg hclose
  apply exists_zero_of_center_norm_lt_boundary hr hg
  intro z hz
  have hc := hclose c (mem_closedBall_self hr.le)
  simp only [hfc, sub_zero] at hc
  have he := hclose z (sphere_subset_closedBall hz)
  have hl : ‖f w‖ ≤ ‖f z‖ := hmin hz
  have hn := norm_sub_norm_le (f z) (g z)
  rw [norm_sub_rev] at hn
  linarith

/-- The normalized restricted series with actual integer digits. -/
def integerDigitFunction (d : ℕ → ℤ) (z : ℂ) : ℂ :=
  1 - ∑' n : ℕ, (d n : ℂ) * z^(n+1)

/-- Integer polynomial truncations preserve the entire coefficient alphabet. -/
def truncation (d : ℕ → ℤ) (N : ℕ) : ℤ[X] :=
  1 - ∑ n ∈ range N, monomial (n+1) (d n)

theorem truncation_coeff_zero (d : ℕ → ℤ) (N : ℕ) :
    (truncation d N).coeff 0 = 1 := by
  simp [truncation, finset_sum_coeff, coeff_monomial]

theorem truncation_coeff_succ (d : ℕ → ℤ) (N k : ℕ) :
    (truncation d N).coeff (k+1) = if k < N then -(d k) else 0 := by
  simp [truncation, finset_sum_coeff, coeff_monomial, Nat.add_right_cancel_iff, coeff_one]
  split_ifs <;> simp_all

theorem truncation_nonzero (d : ℕ → ℤ) (N : ℕ) : truncation d N ≠ 0 := by
  intro h
  have hc := truncation_coeff_zero d N
  rw [h, coeff_zero] at hc
  norm_num at hc

theorem truncation_heightBound {h : ℤ} (hh : 1 ≤ h) (d : ℕ → ℤ)
    (hd : ∀ n, |d n| ≤ h) (N : ℕ) : HeightBound h (truncation d N) := by
  intro k
  cases k with
  | zero => simpa [truncation_coeff_zero] using hh
  | succ k =>
      rw [truncation_coeff_succ]
      split_ifs
      · simpa using hd k
      · simpa using (le_trans (by norm_num : (0 : ℤ) ≤ 1) hh)

theorem truncation_eval (d : ℕ → ℤ) (N : ℕ) (z : ℂ) :
    (truncation d N).eval₂ (Int.castRingHom ℂ) z =
      1 - ∑ n ∈ range N, (d n : ℂ) * z^(n+1) := by
  simp [truncation, eval₂_finset_sum, eval₂_sub]

/-- Bounded integer digits define a holomorphic function on the open unit disk. -/
theorem integerDigitFunction_differentiableOn {h : ℤ} (d : ℕ → ℤ)
    (hd : ∀ n, |d n| ≤ h) :
    DifferentiableOn ℂ (integerDigitFunction d) (ball 0 1) := by
  have hdR : ∀ n, |(d n : ℝ)| ≤ (h : ℝ) := by
    intro n
    exact_mod_cast hd n
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa using hz
  have ht := (Continuation.hasDerivAt_complex_digit_series hnorm hdR).const_sub 1
  simpa only [integerDigitFunction, Complex.ofReal_intCast] using
    ht.differentiableAt.differentiableWithinAt

/-- The nonzero constant coefficient prevents local identically-zero degeneracy. -/
theorem integerDigitFunction_zero (d : ℕ → ℤ) : integerDigitFunction d 0 = 1 := by
  simp [integerDigitFunction]

/-- Uniform convergence holds on every closed disk strictly inside the unit disk. -/
theorem truncations_tendstoUniformlyOn {h : ℤ} (hh : 0 ≤ h) (d : ℕ → ℤ)
    (hd : ∀ n, |d n| ≤ h) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn
      (fun N z => (truncation d N).eval₂ (Int.castRingHom ℂ) z)
      (integerDigitFunction d) atTop (closedBall 0 r) := by
  have hrnorm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hs : Summable (fun n : ℕ => r^n) := summable_geometric_of_norm_lt_one hrnorm
  have hm : Summable (fun n : ℕ => (h : ℝ) * r^(n+1)) := by
    simpa only [pow_succ] using (hs.mul_right r).mul_left (h : ℝ)
  have hdR : ∀ n, |(d n : ℝ)| ≤ (h : ℝ) := by
    intro n
    exact_mod_cast hd n
  have hsum := tendstoUniformlyOn_tsum_nat (s := closedBall (0 : ℂ) r) (f := fun (n : ℕ) (z : ℂ) => (d n : ℂ) * z^(n+1)) hm
  have hb : ∀ n (z : ℂ), z ∈ closedBall 0 r →
      ‖(d n : ℂ) * z^(n+1)‖ ≤ (h : ℝ) * r^(n+1) := by
    intro n z hz
    have hzr : ‖z‖ ≤ r := by simpa using hz
    rw [norm_mul, Complex.norm_intCast, norm_pow]
    exact mul_le_mul (hdR n) (pow_le_pow_left₀ (norm_nonneg z) hzr _)
      (pow_nonneg (norm_nonneg z) _) (by exact_mod_cast hh)
  have hu := hsum hb
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with N hN z hz
  have hv := hN z hz
  simpa [truncation_eval, integerDigitFunction, dist_eq_norm,
    sub_sub_sub_cancel_left, norm_sub_rev] using hv

/-- Every zero in the unit disk admits arbitrarily small zero-free boundary
circles. The constant coefficient rules out the identically-zero branch. -/
theorem analytic_exists_isolating_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r < ε ∧ closedBall z r ⊆ ball 0 1 ∧
      ∀ w ∈ sphere z r, f w ≠ 0 := by
  have hzU : z ∈ ball (0 : ℂ) 1 := by simpa using hz
  have ha := hf.analyticOnNhd isOpen_ball
  have hne : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
    rcases (ha z hzU).eventually_eq_zero_or_eventually_ne_zero with he | hn
    · have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected hzU he
      have hbad := hzero (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)
      exact False.elim (hf0 hbad)
    · exact hn
  have hpunct : ∀ᶠ w in 𝓝 z, w ≠ z → f w ≠ 0 := by
    simpa using (eventually_nhdsWithin_iff.mp hne)
  have hunit : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds hzU
  obtain ⟨η, hη, hlocal⟩ := Metric.eventually_nhds_iff.mp (hpunct.and hunit)
  let r : ℝ := min (η / 2) (ε / 2)
  have hr : 0 < r := lt_min (half_pos hη) (half_pos hε)
  have hrη : r < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  have hrε : r < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
  refine ⟨r, hr, hrε, ?_, ?_⟩
  · intro w hw
    exact (hlocal (lt_of_le_of_lt hw hrη)).2
  · intro w hw
    exact (hlocal (lt_of_le_of_lt (sphere_subset_closedBall hw) hrη)).1
      (ne_of_mem_sphere hw hr.ne')

/-- The normalized bounded integer series has arbitrarily small isolating circles. -/
theorem exists_isolating_ball {h : ℤ} (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r < ε ∧ closedBall z r ⊆ ball 0 1 ∧
      ∀ w ∈ sphere z r, integerDigitFunction d w ≠ 0 :=
  analytic_exists_isolating_ball (integerDigitFunction_differentiableOn d hd)
    (by simp [integerDigitFunction_zero]) hz hε

/-- Locally uniform polynomial approximation transfers a zero of a nonzero
analytic function to the existing bounded-height root closure. All approximating
polynomials carry actual integer coefficient-height bounds. -/
theorem analytic_zero_mem_rootClosure_of_uniform_polynomials {h : ℤ}
    (f : ℂ → ℂ) (p : ℕ → ℤ[X])
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0)
    (hpnonzero : ∀ N, p N ≠ 0) (hpheight : ∀ N, HeightBound h (p N))
    (huniform : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      TendstoUniformlyOn (fun N z => (p N).eval₂ (Int.castRingHom ℂ) z)
        f atTop (closedBall 0 r))
    {z : ℂ} (hz : ‖z‖ < 1) (hzero : f z = 0) : z ∈ rootClosure h := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; nlinarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hgap : 0 < R - ‖z‖ := by dsimp [R]; linarith
  obtain ⟨r, hr, hrsmall, hinside, hboundary⟩ :=
    analytic_exists_isolating_ball hf hf0 hz (lt_min hε hgap)
  have hrε : r < ε := lt_of_lt_of_le hrsmall (min_le_left _ _)
  have hrR : r < R - ‖z‖ := lt_of_lt_of_le hrsmall (min_le_right _ _)
  have hsubset : closedBall z r ⊆ closedBall (0 : ℂ) R := by
    intro w hw
    have hdw : dist w z ≤ r := hw
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (w-z) z
    simp only [mem_closedBall, dist_zero_right]
    rw [← dist_eq_norm] at htri
    linarith
  have hfcont : ContinuousOn f (closedBall z r) :=
    hf.continuousOn.mono hinside
  obtain ⟨δ, hδ, hstable⟩ := uniform_zero_stability hr hfcont hzero hboundary
  have hconv := huniform hR0.le hR1
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hconv δ hδ).exists
  have hp : Differentiable ℂ
      (fun w => (p N).eval₂ (Int.castRingHom ℂ) w) := by
    simpa only [eval_map] using
      ((p N).map (Int.castRingHom ℂ)).differentiable
  obtain ⟨w, hw, hroot⟩ := hstable
    (fun w => (p N).eval₂ (Int.castRingHom ℂ) w) hp.diffContOnCl
    (fun w hw => by simpa only [dist_eq_norm, norm_sub_rev] using hN w (hsubset hw))
  refine ⟨w, ⟨p N, hpnonzero N, hpheight N, hroot⟩, ?_⟩
  rw [dist_comm]
  exact lt_trans hw hrε

/-- A zero of a bounded-integer-digit series strictly inside the unit disk
belongs to the existing closure of bounded-height integer polynomial roots.
All approximants, their height bounds, and their nearby roots are constructed. -/
theorem bounded_integer_series_zero_mem_rootClosure {h : ℤ} (hh : 1 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) {z : ℂ} (hz : ‖z‖ < 1)
    (hzero : 1 - ∑' n : ℕ, (d n : ℂ) * z^(n+1) = 0) :
    z ∈ rootClosure h :=
  analytic_zero_mem_rootClosure_of_uniform_polynomials (integerDigitFunction d) (truncation d)
    (integerDigitFunction_differentiableOn d hd) (by simp [integerDigitFunction_zero])
    (truncation_nonzero d) (truncation_heightBound hh d hd)
    (truncations_tendstoUniformlyOn (by omega) d hd) hz hzero

/-- Exterior version in the connectedness-locus coordinate, using the already
proved inversion symmetry of the actual root closure. -/
theorem exterior_series_zero_mem_rootClosure {h : ℤ} (hh : 1 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) {c : ℂ} (hc : 1 < ‖c‖)
    (hzero : 1 - ∑' n : ℕ, (d n : ℂ) * (c⁻¹)^(n+1) = 0) :
    c ∈ rootClosure h := by
  apply (rootClosure_inv_iff h c).mp
  apply bounded_integer_series_zero_mem_rootClosure hh d hd _ hzero
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hc

/-- The same series with an arbitrary nonzero integer constant coefficient. -/
def integerSeries (a : ℤ) (d : ℕ → ℤ) (z : ℂ) : ℂ :=
  (a : ℂ) - ∑' n : ℕ, (d n : ℂ) * z^(n+1)

/-- General integer-constant polynomial truncation. -/
def generalTruncation (a : ℤ) (d : ℕ → ℤ) (N : ℕ) : ℤ[X] :=
  C (a - 1) + truncation d N

theorem generalTruncation_coeff_zero (a : ℤ) (d : ℕ → ℤ) (N : ℕ) :
    (generalTruncation a d N).coeff 0 = a := by
  simp [generalTruncation, truncation_coeff_zero]

theorem generalTruncation_coeff_succ (a : ℤ) (d : ℕ → ℤ) (N k : ℕ) :
    (generalTruncation a d N).coeff (k+1) = if k < N then -(d k) else 0 := by
  rw [generalTruncation, coeff_add, coeff_C, truncation_coeff_succ]
  simp

theorem generalTruncation_nonzero (a : ℤ) (ha : a ≠ 0) (d : ℕ → ℤ) (N : ℕ) :
    generalTruncation a d N ≠ 0 := by
  intro hp
  have hc := generalTruncation_coeff_zero a d N
  rw [hp, coeff_zero] at hc
  exact ha hc.symm

theorem generalTruncation_heightBound {h a : ℤ} (ha : |a| ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) (N : ℕ) :
    HeightBound h (generalTruncation a d N) := by
  intro k
  cases k with
  | zero => simpa [generalTruncation_coeff_zero] using ha
  | succ k =>
      rw [generalTruncation_coeff_succ]
      split_ifs
      · simpa using hd k
      · simpa using (le_trans (abs_nonneg a) ha)

theorem generalTruncation_eval (a : ℤ) (d : ℕ → ℤ) (N : ℕ) (z : ℂ) :
    (generalTruncation a d N).eval₂ (Int.castRingHom ℂ) z =
      (a : ℂ) - ∑ n ∈ range N, (d n : ℂ) * z^(n+1) := by
  rw [generalTruncation, eval₂_add, eval₂_C, truncation_eval]
  change ((a - 1 : ℤ) : ℂ) + (1 - _) = (a : ℂ) - _
  push_cast
  ring

/-- The general integer-constant series is holomorphic throughout the disk. -/
theorem integerSeries_differentiableOn {h : ℤ} (a : ℤ) (d : ℕ → ℤ)
    (hd : ∀ n, |d n| ≤ h) : DifferentiableOn ℂ (integerSeries a d) (ball 0 1) := by
  have heq : integerSeries a d = fun z => ((a : ℂ) - 1) + integerDigitFunction d z := by
    funext z
    simp only [integerSeries, integerDigitFunction]
    ring
  rw [heq]
  exact (differentiableOn_const ((a : ℂ) - 1)).add (integerDigitFunction_differentiableOn d hd)

/-- Changing the constant coefficient does not affect uniform tail convergence. -/
theorem generalTruncations_tendstoUniformlyOn {h : ℤ} (hh : 0 ≤ h)
    (a : ℤ) (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn
      (fun N z => (generalTruncation a d N).eval₂ (Int.castRingHom ℂ) z)
      (integerSeries a d) atTop (closedBall 0 r) := by
  have hu := truncations_tendstoUniformlyOn hh d hd hr0 hr1
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with N hN z hz
  simpa [generalTruncation_eval, integerSeries, truncation_eval, integerDigitFunction,
    dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hN z hz

/-- General initial coefficient version: every zero in the disk of any
nonzero-constant bounded-integer series belongs to the actual root closure. -/
theorem bounded_integer_general_series_zero_mem_rootClosure {h a : ℤ}
    (ha : a ≠ 0) (hah : |a| ≤ h) (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1)
    (hzero : (a : ℂ) - ∑' n : ℕ, (d n : ℂ) * z^(n+1) = 0) :
    z ∈ rootClosure h := by
  apply analytic_zero_mem_rootClosure_of_uniform_polynomials
    (integerSeries a d) (generalTruncation a d)
    (integerSeries_differentiableOn a d hd) _
    (generalTruncation_nonzero a ha d) (generalTruncation_heightBound hah d hd)
    (generalTruncations_tendstoUniformlyOn ((abs_nonneg a).trans hah) a d hd) hz hzero
  simpa [integerSeries] using (show (a : ℂ) ≠ 0 by exact_mod_cast ha)

end ArithmeticTopology.RootSeries

#print axioms ArithmeticTopology.RootSeries.exists_zero_of_center_norm_lt_boundary
#print axioms ArithmeticTopology.RootSeries.uniform_zero_stability

#print axioms ArithmeticTopology.RootSeries.truncation_coeff_zero

#print axioms ArithmeticTopology.RootSeries.truncation_coeff_succ

#print axioms ArithmeticTopology.RootSeries.truncation_nonzero

#print axioms ArithmeticTopology.RootSeries.truncation_heightBound

#print axioms ArithmeticTopology.RootSeries.truncation_eval

#print axioms ArithmeticTopology.RootSeries.integerDigitFunction_differentiableOn

#print axioms ArithmeticTopology.RootSeries.integerDigitFunction_zero

#print axioms ArithmeticTopology.RootSeries.truncations_tendstoUniformlyOn

#print axioms ArithmeticTopology.RootSeries.exists_isolating_ball

#print axioms ArithmeticTopology.RootSeries.bounded_integer_series_zero_mem_rootClosure

#print axioms ArithmeticTopology.RootSeries.exterior_series_zero_mem_rootClosure

#print axioms ArithmeticTopology.RootSeries.analytic_exists_isolating_ball

#print axioms ArithmeticTopology.RootSeries.analytic_zero_mem_rootClosure_of_uniform_polynomials

#print axioms ArithmeticTopology.RootSeries.generalTruncation_coeff_zero

#print axioms ArithmeticTopology.RootSeries.generalTruncation_coeff_succ

#print axioms ArithmeticTopology.RootSeries.generalTruncation_nonzero

#print axioms ArithmeticTopology.RootSeries.generalTruncation_heightBound

#print axioms ArithmeticTopology.RootSeries.generalTruncation_eval

#print axioms ArithmeticTopology.RootSeries.integerSeries_differentiableOn

#print axioms ArithmeticTopology.RootSeries.generalTruncations_tendstoUniformlyOn

#print axioms ArithmeticTopology.RootSeries.bounded_integer_general_series_zero_mem_rootClosure
