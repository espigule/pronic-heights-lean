import ArithmeticTopology.RootSeries
import Mathlib.Algebra.Polynomial.Monic

/-!
# Actual monic polynomial approximation

The monic root set consists of actual integer polynomial witnesses with a
leading coefficient equal to one and the unchanged coefficient-height bound.
Reversing the normalized truncations proves the exterior series inclusion.
-/

noncomputable section
open Filter Set Metric Polynomial Finset
open scoped Topology

namespace ArithmeticTopology.MonicApproximation

/-- Roots of actual monic integer polynomials with the original height bound. -/
def monicRootSet (h : ℤ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p.Monic ∧ HeightBound h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

def monicRootClosure (h : ℤ) : Set ℂ := closure (monicRootSet h)

theorem monicRootSet_subset_rootSet (h : ℤ) : monicRootSet h ⊆ rootSet h := by
  rintro z ⟨p, hp, hh, hz⟩
  exact ⟨p, hp.ne_zero, hh, hz⟩

theorem monicRootClosure_subset_rootClosure (h : ℤ) :
    monicRootClosure h ⊆ rootClosure h := closure_mono (monicRootSet_subset_rootSet h)

/-- A normalized integer truncation has a monic reversal. -/
theorem reverse_truncation_monic (d : ℕ → ℤ) (N : ℕ) :
    (RootSeries.truncation d N).reverse.Monic := by
  have ht : (RootSeries.truncation d N).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    exact Or.inr (by rw [RootSeries.truncation_coeff_zero]; norm_num)
  change (RootSeries.truncation d N).reverse.leadingCoeff = 1
  rw [reverse_leadingCoeff, trailingCoeff, ht, RootSeries.truncation_coeff_zero]

/-- Approximation retains the actual family of polynomials producing the
nearby roots, allowing the witness property to be used after inversion. -/
theorem zero_mem_closure_polynomial_sequence (f : ℂ → ℂ) (p : ℕ → ℤ[X])
    (hf : DifferentiableOn ℂ f (ball 0 1))
    {z : ℂ} (hz : ‖z‖ < 1) (hzero : f z = 0)
    (hisolating : ∀ {ε : ℝ}, 0 < ε → ∃ r > 0, r < ε ∧
      closedBall z r ⊆ ball 0 1 ∧ ∀ w ∈ sphere z r, f w ≠ 0)
    (huniform : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      TendstoUniformlyOn (fun N w => (p N).eval₂ (Int.castRingHom ℂ) w)
        f atTop (closedBall 0 r)) :
    z ∈ closure {w : ℂ | ∃ N : ℕ, (p N).eval₂ (Int.castRingHom ℂ) w = 0} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; nlinarith [norm_nonneg z]
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hgap : 0 < R - ‖z‖ := by dsimp [R]; linarith
  obtain ⟨r, hr, hrsmall, hinside, hboundary⟩ := hisolating (lt_min hε hgap)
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
  obtain ⟨δ, hδ, hstable⟩ := RootSeries.uniform_zero_stability hr
    (hf.continuousOn.mono hinside) hzero hboundary
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp (huniform hR0.le hR1) δ hδ).exists
  have hp : Differentiable ℂ (fun w => (p N).eval₂ (Int.castRingHom ℂ) w) := by
    simpa only [eval_map] using ((p N).map (Int.castRingHom ℂ)).differentiable
  obtain ⟨w, hw, hroot⟩ := hstable (fun w => (p N).eval₂ (Int.castRingHom ℂ) w)
    hp.diffContOnCl
    (fun w hw => by simpa only [dist_eq_norm, norm_sub_rev] using hN w (hsubset hw))
  refine ⟨w, ⟨N, hroot⟩, ?_⟩
  rw [dist_comm]
  exact lt_trans hw hrε

/-- Inverting a normalized restricted-series zero gives a limit of actual
monic integer polynomial roots with exactly the original height bound. -/
theorem normalized_series_zero_inv_mem_monicRootClosure {h : ℤ} (hh : 1 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) {z : ℂ} (hz : ‖z‖ < 1)
    (hzero : 1 - ∑' n : ℕ, (d n : ℂ) * z^(n+1) = 0) :
    z⁻¹ ∈ monicRootClosure h := by
  have hmem := zero_mem_closure_polynomial_sequence
    (RootSeries.integerDigitFunction d) (RootSeries.truncation d)
    (RootSeries.integerDigitFunction_differentiableOn d hd) hz hzero
    (RootSeries.exists_isolating_ball d hd hz)
    (RootSeries.truncations_tendstoUniformlyOn (by omega) d hd)
  have hz0 : z ≠ 0 := by
    intro heq
    simp [heq] at hzero
  have hi := mem_closure_image (continuousAt_inv₀ hz0) hmem
  apply closure_mono _ hi
  rintro _ ⟨w, ⟨N, hw⟩, rfl⟩
  have hw0 : w ≠ 0 := by
    intro heq
    simp [heq, RootSeries.truncation_eval, RootSeries.truncation_coeff_zero] at hw
  exact ⟨(RootSeries.truncation d N).reverse, reverse_truncation_monic d N,
    heightBound_reverse (RootSeries.truncation_heightBound hh d hd N),
    (reciprocal_root_iff (RootSeries.truncation d N) hw0).mpr hw⟩

/-- Exterior-coordinate form of the genuine monic series-to-root-closure bridge. -/
theorem exterior_series_zero_mem_monicRootClosure {h : ℤ} (hh : 1 ≤ h)
    (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ h) {c : ℂ} (hc : 1 < ‖c‖)
    (hzero : 1 - ∑' n : ℕ, (d n : ℂ) * (c⁻¹)^(n+1) = 0) :
    c ∈ monicRootClosure h := by
  have hnorm : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  simpa only [inv_inv] using normalized_series_zero_inv_mem_monicRootClosure hh d hd hnorm hzero

/-- Add a distant leading coefficient one without overlapping existing coefficients. -/
def monicAugment (p : ℤ[X]) (N : ℕ) : ℤ[X] := X^(p.natDegree+1+N) + p

theorem monicAugment_monic (p : ℤ[X]) (N : ℕ) : (monicAugment p N).Monic := by
  apply monic_X_pow_add
  apply lt_of_le_of_lt degree_le_natDegree
  exact_mod_cast (show p.natDegree < p.natDegree + 1 + N by omega)

theorem monicAugment_heightBound {h : ℤ} (hh : 1 ≤ h) (p : ℤ[X])
    (hp : HeightBound h p) (N : ℕ) : HeightBound h (monicAugment p N) := by
  intro k
  rw [monicAugment, coeff_add, coeff_X_pow]
  by_cases hk : p.natDegree + 1 + N = k
  · have hpk : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simpa [hk, hpk] using hh
  · simpa [hk, Ne.symm hk] using hp k

theorem monicAugment_eval (p : ℤ[X]) (N : ℕ) (z : ℂ) :
    (monicAugment p N).eval₂ (Int.castRingHom ℂ) z =
      z^(p.natDegree+1+N) + p.eval₂ (Int.castRingHom ℂ) z := by
  simp [monicAugment, eval₂_pow]

/-- High-degree monic augmentation converges uniformly on every smaller disk. -/
theorem monicAugment_tendstoUniformlyOn (p : ℤ[X]) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    TendstoUniformlyOn (fun N z => (monicAugment p N).eval₂ (Int.castRingHom ℂ) z)
      (fun z => p.eval₂ (Int.castRingHom ℂ) z) atTop (closedBall 0 r) := by
  have ht : Tendsto (fun N : ℕ => r^(p.natDegree+1) * r^N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
      (r^(p.natDegree+1))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with N hN z hz
  have hzr : ‖z‖ ≤ r := by simpa using hz
  rw [dist_eq_norm, monicAugment_eval]
  have heq : p.eval₂ (Int.castRingHom ℂ) z -
      (z^(p.natDegree+1+N) + p.eval₂ (Int.castRingHom ℂ) z) =
        -z^(p.natDegree+1+N) := by ring
  rw [heq, norm_neg, norm_pow]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (norm_nonneg z) hzr _)
  simpa only [pow_add] using hN

/-- Nonzero integer polynomials admit arbitrarily small isolating circles at
any point in the disk, including roots at zero and vanishing constant terms. -/
theorem polynomial_exists_isolating_ball (p : ℤ[X]) (hp : p ≠ 0)
    {z : ℂ} (hz : ‖z‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r < ε ∧ closedBall z r ⊆ ball 0 1 ∧
      ∀ w ∈ sphere z r, p.eval₂ (Int.castRingHom ℂ) w ≠ 0 := by
  have hmap : p.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (show Function.Injective (Int.castRingHom ℂ) from Int.cast_injective)).mpr hp
  have hd : Differentiable ℂ (fun w => p.eval₂ (Int.castRingHom ℂ) w) := by
    simpa only [eval_map] using (p.map (Int.castRingHom ℂ)).differentiable
  have ha : AnalyticOnNhd ℂ (fun w => p.eval₂ (Int.castRingHom ℂ) w) univ :=
    hd.differentiableOn.analyticOnNhd isOpen_univ
  have hne : ∀ᶠ w in 𝓝[≠] z, p.eval₂ (Int.castRingHom ℂ) w ≠ 0 := by
    rcases (ha z (mem_univ z)).eventually_eq_zero_or_eventually_ne_zero with he | hn
    · have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ z) he
      apply False.elim
      apply hmap
      apply Polynomial.zero_of_eval_zero
      intro w
      simpa only [eval_map] using hzero (mem_univ w)
    · exact hn
  have hpunct : ∀ᶠ w in 𝓝 z, w ≠ z → p.eval₂ (Int.castRingHom ℂ) w ≠ 0 := by
    simpa using (eventually_nhdsWithin_iff.mp hne)
  have hzU : z ∈ ball (0 : ℂ) 1 := by simpa using hz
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

/-- Every bounded-height polynomial root strictly inside the disk is a limit
of monic polynomial roots at the same height. This includes zero. -/
theorem rootSet_inside_mem_monicRootClosure {h : ℤ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) (hroot : z ∈ rootSet h) :
    z ∈ monicRootClosure h := by
  obtain ⟨p, hp, hhpoly, hvalue⟩ := hroot
  have hd : DifferentiableOn ℂ (fun w => p.eval₂ (Int.castRingHom ℂ) w) (ball 0 1) := by
    simpa only [eval_map] using (p.map (Int.castRingHom ℂ)).differentiable.differentiableOn
  have hmem := zero_mem_closure_polynomial_sequence
    (fun w => p.eval₂ (Int.castRingHom ℂ) w) (monicAugment p)
    hd hz hvalue (polynomial_exists_isolating_ball p hp hz) (monicAugment_tendstoUniformlyOn p)
  apply closure_mono _ hmem
  rintro w ⟨N, hN⟩
  exact ⟨monicAugment p N, monicAugment_monic p N,
    monicAugment_heightBound hh p hhpoly N, hN⟩

/-- Monic approximation also holds for limit points throughout the open disk. -/
theorem rootClosure_inside_mem_monicRootClosure {h : ℤ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) (hroot : z ∈ rootClosure h) :
    z ∈ monicRootClosure h := by
  have hlocal : z ∈ closure (rootSet h ∩ ball (0 : ℂ) 1) :=
    isOpen_ball.closure_inter ⟨hroot, by simpa using hz⟩
  have hsub : rootSet h ∩ ball (0 : ℂ) 1 ⊆ monicRootClosure h := by
    intro w hw
    exact rootSet_inside_mem_monicRootClosure hh (by simpa using hw.2) hw.1
  have hc := closure_mono hsub hlocal
  simpa only [monicRootClosure, closure_closure] using hc

/-- Monic and unrestricted root closures coincide on the whole open unit disk. -/
theorem monic_rootClosure_eq_inside_disk {h : ℤ} (hh : 1 ≤ h) :
    monicRootClosure h ∩ ball (0 : ℂ) 1 = rootClosure h ∩ ball (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨monicRootClosure_subset_rootClosure h hz, hd⟩
  · rintro ⟨hz, hd⟩
    exact ⟨rootClosure_inside_mem_monicRootClosure hh (by simpa using hd) hz, hd⟩

/-- The nonreal monic family still consists of actual polynomial witnesses. -/
def monicNonrealRootSet (h : ℤ) : Set ℂ := {z | z ∈ monicRootSet h ∧ z.im ≠ 0}

def monicCoreClosure (h : ℤ) : Set ℂ := closure (monicNonrealRootSet h)

theorem monicCoreClosure_subset_coreClosure (h : ℤ) :
    monicCoreClosure h ⊆ coreClosure h := by
  apply closure_mono
  intro z hz
  exact ⟨monicRootSet_subset_rootSet h hz.1, hz.2⟩

/-- Localization away from the real axis keeps nearby monic roots nonreal. -/
theorem nonreal_monicRootClosure_mem_monicCoreClosure {h : ℤ} {z : ℂ}
    (hz : z ∈ monicRootClosure h) (him : z.im ≠ 0) : z ∈ monicCoreClosure h := by
  have ho : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  exact ho.closure_inter ⟨hz, him⟩

theorem nonrealRootSet_inside_mem_monicCoreClosure {h : ℤ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) (hroot : z ∈ nonrealRootSet h) :
    z ∈ monicCoreClosure h :=
  nonreal_monicRootClosure_mem_monicCoreClosure
    (rootSet_inside_mem_monicRootClosure hh hz hroot.1) hroot.2

/-- The core version includes real limit points reached by nonreal roots. -/
theorem coreClosure_inside_mem_monicCoreClosure {h : ℤ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ < 1) (hroot : z ∈ coreClosure h) :
    z ∈ monicCoreClosure h := by
  have hlocal : z ∈ closure (nonrealRootSet h ∩ ball (0 : ℂ) 1) :=
    isOpen_ball.closure_inter ⟨hroot, by simpa using hz⟩
  have hsub : nonrealRootSet h ∩ ball (0 : ℂ) 1 ⊆ monicCoreClosure h := by
    intro w hw
    exact nonrealRootSet_inside_mem_monicCoreClosure hh (by simpa using hw.2) hw.1
  have hc := closure_mono hsub hlocal
  simpa only [monicCoreClosure, closure_closure] using hc

/-- Monic and unrestricted nonreal-root closures coincide on the open disk. -/
theorem monic_coreClosure_eq_inside_disk {h : ℤ} (hh : 1 ≤ h) :
    monicCoreClosure h ∩ ball (0 : ℂ) 1 = coreClosure h ∩ ball (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨monicCoreClosure_subset_coreClosure h hz, hd⟩
  · rintro ⟨hz, hd⟩
    exact ⟨coreClosure_inside_mem_monicCoreClosure hh (by simpa using hd) hz, hd⟩

end ArithmeticTopology.MonicApproximation

#print axioms ArithmeticTopology.MonicApproximation.monicRootSet_subset_rootSet
#print axioms ArithmeticTopology.MonicApproximation.monicRootClosure_subset_rootClosure
#print axioms ArithmeticTopology.MonicApproximation.reverse_truncation_monic
#print axioms ArithmeticTopology.MonicApproximation.zero_mem_closure_polynomial_sequence
#print axioms ArithmeticTopology.MonicApproximation.normalized_series_zero_inv_mem_monicRootClosure
#print axioms ArithmeticTopology.MonicApproximation.exterior_series_zero_mem_monicRootClosure

#print axioms ArithmeticTopology.MonicApproximation.monicAugment_monic

#print axioms ArithmeticTopology.MonicApproximation.monicAugment_heightBound

#print axioms ArithmeticTopology.MonicApproximation.monicAugment_eval

#print axioms ArithmeticTopology.MonicApproximation.monicAugment_tendstoUniformlyOn

#print axioms ArithmeticTopology.MonicApproximation.polynomial_exists_isolating_ball

#print axioms ArithmeticTopology.MonicApproximation.rootSet_inside_mem_monicRootClosure

#print axioms ArithmeticTopology.MonicApproximation.rootClosure_inside_mem_monicRootClosure

#print axioms ArithmeticTopology.MonicApproximation.monic_rootClosure_eq_inside_disk

#print axioms ArithmeticTopology.MonicApproximation.monicCoreClosure_subset_coreClosure

#print axioms ArithmeticTopology.MonicApproximation.nonreal_monicRootClosure_mem_monicCoreClosure

#print axioms ArithmeticTopology.MonicApproximation.nonrealRootSet_inside_mem_monicCoreClosure

#print axioms ArithmeticTopology.MonicApproximation.coreClosure_inside_mem_monicCoreClosure

#print axioms ArithmeticTopology.MonicApproximation.monic_coreClosure_eq_inside_disk
