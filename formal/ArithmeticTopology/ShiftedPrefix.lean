import ArithmeticTopology.WholePlaneGeometry

/-!
# Prescribed translations from actual finite prefixes

The shifted-prefix approximation step in nonreal regularity. The shift is an
arbitrary complex number, and the prefix length can be required to exceed any
prescribed bound. No crossing or carrier hypothesis is needed for this analytic
realization. Carrier existence remains a separate geometric obligation.
-/

noncomputable section
open Filter Set Metric Polynomial Finset
open scoped Topology

namespace ArithmeticTopology.ShiftedPrefix

/-- An actual normalized integer prefix with a prescribed final complex shift. -/
def shiftedPrefix (d : ℕ → ℤ) (N : ℕ) (w z : ℂ) : ℂ :=
  (RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) z - w * z^(N+1)

/-- Prescribing the scaled prefix translation adds a uniformly vanishing term
on every closed disk strictly inside the unit disk. -/
theorem shiftedPrefix_tendstoUniformlyOn {h : ℤ} (hh : 0 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) (w : ℂ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun N z => shiftedPrefix d N w z)
      (RootSeries.integerDigitFunction d) atTop (closedBall 0 r) := by
  have ht : Tendsto (fun N : ℕ => ‖w‖ * r^(N+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, mul_zero, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const r).const_mul ‖w‖
  have hu := RootSeries.truncations_tendstoUniformlyOn hh d hd hr0 hr1
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (ε / 2) (half_pos hε),
    (tendsto_order.mp ht).2 (ε / 2) (half_pos hε)] with N hN hp z hz
  have hnorm : ‖z‖ ≤ r := by simpa using hz
  have hb : ‖w * z^(N+1)‖ ≤ ‖w‖ * r^(N+1) := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg z) hnorm _) (norm_nonneg w)
  have he := hN z hz
  have hdistance := dist_triangle (RootSeries.integerDigitFunction d z)
    ((RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) z)
    (shiftedPrefix d N w z)
  have hlast : dist ((RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) z)
      (shiftedPrefix d N w z) = ‖w * z^(N+1)‖ := by
    simp [dist_eq_norm, shiftedPrefix]
  rw [hlast] at hdistance
  linarith

/-- Every shifted finite prefix is an actual complex polynomial function. -/
theorem shiftedPrefix_differentiable (d : ℕ → ℤ) (N : ℕ) (w : ℂ) :
    Differentiable ℂ (shiftedPrefix d N w) := by
  have hp : Differentiable ℂ
      (fun z => (RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) z) := by
    simpa only [eval_map] using
      ((RootSeries.truncation d N).map (Int.castRingHom ℂ)).differentiable
  exact hp.sub ((differentiable_const w).mul (differentiable_id.pow (N+1)))

/-- The finite prefix has constant coefficient one, regardless of the shift. -/
theorem shiftedPrefix_zero (d : ℕ → ℤ) (N : ℕ) (w : ℂ) :
    shiftedPrefix d N w 0 = 1 := by
  simp [shiftedPrefix, RootSeries.truncation_eval, RootSeries.truncation_coeff_zero]

/-- At every normalized bounded-digit series zero, every prescribed complex
translation is realized arbitrarily nearby by arbitrarily long actual prefixes.
This is the analytic shifted-prefix step; no geometric carrier is assumed. -/
theorem zero_mem_closure_shifted_prefix_roots {h : ℤ} (hh : 0 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) (w : ℂ) (M : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) (hzero : RootSeries.integerDigitFunction d z = 0) :
    z ∈ closure {y : ℂ | ∃ N : ℕ, M ≤ N ∧ shiftedPrefix d N w y = 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; nlinarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hgap : 0 < R - ‖z‖ := by dsimp [R]; linarith
  obtain ⟨r, hr, hrsmall, hinside, hboundary⟩ :=
    RootSeries.exists_isolating_ball d hd hz (lt_min hε hgap)
  have hrε : r < ε := lt_of_lt_of_le hrsmall (min_le_left _ _)
  have hrR : r < R - ‖z‖ := lt_of_lt_of_le hrsmall (min_le_right _ _)
  have hsubset : closedBall z r ⊆ closedBall (0 : ℂ) R := by
    intro y hy
    have hdy : dist y z ≤ r := hy
    have htri : ‖y‖ ≤ ‖y-z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y-z) z
    simp only [mem_closedBall, dist_zero_right]
    rw [← dist_eq_norm] at htri
    linarith
  obtain ⟨δ, hδ, hstable⟩ := RootSeries.uniform_zero_stability hr
    ((RootSeries.integerDigitFunction_differentiableOn d hd).continuousOn.mono hinside)
    hzero hboundary
  have hconv := shiftedPrefix_tendstoUniformlyOn hh d hd w hR0.le hR1
  obtain ⟨N, hN, hNM⟩ :=
    ((Metric.tendstoUniformlyOn_iff.mp hconv δ hδ).and (eventually_ge_atTop M)).exists
  obtain ⟨y, hy, hroot⟩ := hstable (shiftedPrefix d N w)
    (shiftedPrefix_differentiable d N w).diffContOnCl
    (fun y hy => by simpa only [dist_eq_norm, norm_sub_rev] using hN y (hsubset hy))
  refine ⟨y, ⟨N, hNM, hroot⟩, ?_⟩
  rw [dist_comm]
  exact lt_trans hy hrε

/-- The exterior-coordinate scaled difference of a normalized finite prefix. -/
def prefixTranslation (d : ℕ → ℤ) (N : ℕ) (c : ℂ) : ℂ :=
  c^(N+1) * (RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) c⁻¹

/-- Exact conversion between the analytic perturbation equation and a prescribed
finite-prefix translation. -/
theorem shiftedPrefix_eq_zero_iff (d : ℕ → ℤ) (N : ℕ) (w : ℂ)
    {c : ℂ} (hc : c ≠ 0) :
    shiftedPrefix d N w c⁻¹ = 0 ↔ prefixTranslation d N c = w := by
  rw [shiftedPrefix, sub_eq_zero]
  constructor
  · intro he
    rw [prefixTranslation, he, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hc, one_pow,
      mul_one]
  · intro he
    have hh := congrArg (fun v : ℂ => c⁻¹^(N+1) * v) he
    have hcancel : c⁻¹^(N+1) * c^(N+1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc, one_pow]
    calc
      (RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) c⁻¹ =
          c⁻¹^(N+1) * w := by
        simpa only [prefixTranslation, ← mul_assoc, hcancel, one_mul] using hh
      _ = w * c⁻¹^(N+1) := mul_comm _ _

/-- The actual finite translation varies continuously at every exterior point. -/
theorem prefixTranslation_continuousAt (d : ℕ → ℤ) (N : ℕ)
    {c : ℂ} (hc : c ≠ 0) : ContinuousAt (prefixTranslation d N) c := by
  have hp : Continuous (fun z =>
      (RootSeries.truncation d N).eval₂ (Int.castRingHom ℂ) z) := by
    simpa only [eval_map] using
      ((RootSeries.truncation d N).map (Int.castRingHom ℂ)).continuous
  exact (continuousAt_id.pow (N+1)).mul (hp.continuousAt.comp (continuousAt_inv₀ hc))

/-- Every prescribed normalized prefix translation is attained arbitrarily
nearby in the exterior parameter plane, at arbitrarily large prefix lengths. -/
theorem exterior_zero_mem_closure_prefix_translations {h : ℤ} (hh : 0 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) (w : ℂ) (M : ℕ)
    {c : ℂ} (hc : 1 < ‖c‖)
    (hzero : RootSeries.integerDigitFunction d c⁻¹ = 0) :
    c ∈ closure {b : ℂ | ∃ N : ℕ, M ≤ N ∧ prefixTranslation d N b = w} := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hc))
  have hci : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have hm := zero_mem_closure_shifted_prefix_roots hh d hd w M hci hzero
  have hi := mem_closure_image (continuousAt_inv₀ (inv_ne_zero hc0)) hm
  rw [inv_inv] at hi
  apply closure_mono _ hi
  rintro _ ⟨y, ⟨N, hN, hy⟩, rfl⟩
  have hy0 : y ≠ 0 := by
    intro he
    simp [he, shiftedPrefix_zero] at hy
  refine ⟨N, hN, ?_⟩
  exact (shiftedPrefix_eq_zero_iff d N w (inv_ne_zero hy0)).mp (by simpa using hy)

/-- A concrete local geometric condition sufficient for the last step of
regularity: nearby parameters whose actual finite-prefix translations enter an
open translation window have connected actual attractors. The theorem proves
interiority and zero approximation from that condition, not carrier existence.
The hypothesis is only a window membership test; it does not assume interiority
or the desired closure-of-interior conclusion. -/
theorem closure_interior_core_of_prefix_window {h : ℕ} (hh : 1 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ (h : ℤ))
    {c : ℂ} (hc : 1 < ‖c‖)
    (hzero : RootSeries.integerDigitFunction d c⁻¹ = 0)
    (w : ℂ) (M : ℕ) {η : ℝ} (hη : 0 < η)
    {U : Set ℂ} (hU : IsOpen U) (hcU : c ∈ U)
    (hUext : ∀ b ∈ U, 1 < ‖b‖)
    (hwindow : ∀ N : ℕ, M ≤ N → ∀ b ∈ U,
      ‖prefixTranslation d N b - w‖ < η →
      IsConnected (ActualAttractor.attractor h b⁻¹)) :
    c ∈ closure (interior (coreClosure (h : ℤ))) := by
  have happrox := exterior_zero_mem_closure_prefix_translations
    (show (0 : ℤ) ≤ h by omega) d hd w M hc hzero
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨ρ, hρ, hρU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hcU)
  obtain ⟨b, ⟨N, hN, hb⟩, hbc⟩ :=
    Metric.mem_closure_iff.mp happrox (min ε ρ) (lt_min hε hρ)
  have hbU : b ∈ U := hρU (by
    rw [mem_ball, dist_comm]
    exact lt_of_lt_of_le hbc (min_le_right _ _))
  have hb0 : b ≠ 0 := norm_ne_zero_iff.mp
    (ne_of_gt (lt_trans zero_lt_one (hUext b hbU)))
  have hp : ∀ᶠ y in 𝓝 b, ‖prefixTranslation d N y - w‖ < η := by
    have hc' : ContinuousAt (fun y : ℂ => ‖prefixTranslation d N y - w‖) b :=
      ((prefixTranslation_continuousAt d N hb0).sub continuousAt_const).norm
    exact hc'.eventually (gt_mem_nhds (by simpa [hb] using hη))
  have hbint : b ∈ interior (rootClosure (h : ℤ)) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hU.mem_nhds hbU, hp] with y hy hpy
    exact (WholePlaneGeometry.exterior_rootClosure_iff_connected_attractor hh
      (hUext y hy)).mpr (hwindow N hN y hy hpy)
  refine ⟨b, ?_, lt_of_lt_of_le hbc (min_le_left _ _)⟩
  rwa [GeometricInputs.interior_rootClosure_eq_interior_core] at hbint

end ArithmeticTopology.ShiftedPrefix

#print axioms ArithmeticTopology.ShiftedPrefix.zero_mem_closure_shifted_prefix_roots

#print axioms ArithmeticTopology.ShiftedPrefix.closure_interior_core_of_prefix_window
