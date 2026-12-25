import ArithmeticTopology.MonicRootSeries
import ArithmeticTopology.MonicBoundary
import ArithmeticTopology.ParameterPersistence
import ArithmeticTopology.Classification

/-! The exact real slice of the actual bounded-height root closures.
The bounded scalar orbit is constructed by nearest rounding with clipping;
no admissible expansion or invariant-set premise is assumed. -/

noncomputable section
open Set
namespace ArithmeticTopology.RealSlice

/-- Clipped nearest rounding preserves the scalar interval whenever its radius
is at least one half and the endpoint budget is sufficient. -/
theorem clipped_digit {h : ℕ} {R y : ℝ} (hR : 1 / 2 ≤ R)
    (hy : |y| ≤ R + (h : ℝ)) :
    ∃ d : ℤ, |d| ≤ (h : ℤ) ∧ |y - d| ≤ R := by
  by_cases hp : (h : ℝ) < y
  · refine ⟨h, by simp, ?_⟩
    rw [abs_of_nonneg (by push_cast; linarith : 0 ≤ y - (h : ℤ))]
    have hh := (le_abs_self y).trans hy
    push_cast
    linarith
  by_cases hn : y < -(h : ℝ)
  · refine ⟨-(h : ℤ), by simp, ?_⟩
    have hh := (neg_le_abs y).trans hy
    rw [Int.cast_neg]
    rw [abs_of_nonpos (by push_cast; linarith : y - -(h : ℤ) ≤ 0)]
    push_cast
    linarith
  · have habs : |y| ≤ (h : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨hd, herr⟩ := StripInvariance.nearest_admissible (h := h) (lt_of_le_of_lt habs (by linarith))
    exact ⟨round y, hd, herr.trans hR⟩

/-- Every real exterior parameter within the sharp Cauchy radius has an actual
bounded integer expansion of one. -/
theorem real_hasSum_digits {h : ℕ} (_hh : 1 ≤ h) {x : ℝ}
    (hx : 1 < |x|) (hupper : |x| ≤ (h : ℝ) + 1) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
      HasSum (fun n => (d n : ℂ) * ((x : ℂ)⁻¹)^(n+1)) 1 := by
  let R : ℝ := (h : ℝ) / (|x| - 1)
  have hden : 0 < |x| - 1 := by linarith
  have hR : 1 ≤ R := by
    dsimp [R]
    rw [le_div_iff₀ hden]
    linarith
  have hbudget : |x| * R = R + h := by
    dsimp [R]
    field_simp [ne_of_gt hden]
    ring
  let D := {d : ℤ // |d| ≤ (h : ℤ)}
  have hnext : ∀ s : ℝ, |s| ≤ R → ∃ d : D, |x * s - d.val| ≤ R := by
    intro s hs
    have hys : |x*s| ≤ R + h := by
      rw [abs_mul, ← hbudget]
      exact mul_le_mul_of_nonneg_left hs (abs_nonneg x)
    obtain ⟨d, hd, hr⟩ := clipped_digit (by linarith : 1/2 ≤ R) hys
    exact ⟨⟨d, hd⟩, hr⟩
  obtain ⟨s, d, hs0, hs, hstep⟩ :=
    InvariantOrbits.exists_orbit_of_invariant (fun d : D => fun s : ℝ => x*s-d.val)
      (fun s => |s| ≤ R) hnext 1 (by simpa using hR)
  refine ⟨fun n => (d n).val, fun n => (d n).property, ?_⟩
  have hc : 1 < ‖(x : ℂ)‖ := by simpa using hx
  have hrec (n : ℕ) : (s (n+1) : ℂ) = (x : ℂ) * (s n : ℂ) - ((d n).val : ℂ) := by
    exact_mod_cast hstep n
  have hsb (n : ℕ) : ‖(s n : ℂ)‖ ≤ R := by simpa using hs n
  have hdb (n : ℕ) : ‖((d n).val : ℂ)‖ ≤ (h : ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (d n).property
  simpa [hs0] using ParameterPersistence.bounded_complex_orbit_hasSum hc hrec hsb hdb

/-- The nonmonic root closure inherits the sharp upper radius by closedness. -/
theorem rootClosure_norm_le {h : ℤ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ rootClosure h) : ‖z‖ ≤ (h : ℝ) + 1 := by
  exact closure_minimal (fun w hw => (Classification.root_norm_lt_height_add_one hh hw).le)
    (isClosed_le continuous_norm continuous_const) hz

/-- Exact exterior real slice of the monic root closure, including both
outer endpoints and both signs. -/
theorem exterior_real_monic_iff {h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : 1 < |x|) :
    (x : ℂ) ∈ MonicApproximation.monicRootClosure (h : ℤ) ↔ |x| ≤ (h : ℝ) + 1 := by
  constructor
  · intro hm
    have hr := MonicApproximation.monicRootClosure_subset_rootClosure (h : ℤ) hm
    simpa using rootClosure_norm_le (by positivity : (0 : ℤ) ≤ h) hr
  · intro hu
    exact (MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits
      (by exact_mod_cast hh) (by simpa using hx)).mpr (real_hasSum_digits hh hx hu)

/-- Exact exterior real slice of the unrestricted integer-polynomial closure. -/
theorem exterior_real_root_iff {h : ℕ} (hh : 1 ≤ h) {x : ℝ} (hx : 1 < |x|) :
    (x : ℂ) ∈ rootClosure (h : ℤ) ↔ |x| ≤ (h : ℝ) + 1 := by
  constructor
  · intro hr
    simpa using rootClosure_norm_le (by positivity : (0 : ℤ) ≤ h) hr
  · intro hu
    exact MonicApproximation.monicRootClosure_subset_rootClosure (h : ℤ)
      ((exterior_real_monic_iff hh hx).mpr hu)

/-- Monicity leaves the whole real slice unchanged, including zero and the
unit-circle endpoints. The remaining monic-reduction problem is nonreal. -/
theorem real_monic_iff_root {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    (x : ℂ) ∈ MonicApproximation.monicRootClosure (h : ℤ) ↔
      (x : ℂ) ∈ rootClosure (h : ℤ) := by
  by_cases hx : 1 < |x|
  · exact (exterior_real_monic_iff hh hx).trans (exterior_real_root_iff hh hx).symm
  · have hd : (x : ℂ) ∈ Metric.closedBall 0 1 := by
      simpa using (le_of_not_gt hx)
    have he := MonicBoundary.monic_rootClosure_eq_closedDisk
      (show (1 : ℤ) ≤ h by exact_mod_cast hh)
    constructor
    · intro hz
      exact MonicApproximation.monicRootClosure_subset_rootClosure (h : ℤ) hz
    · intro hz
      have hm : (x : ℂ) ∈ MonicApproximation.monicRootClosure (h : ℤ) ∩
          Metric.closedBall 0 1 := by rw [he]; exact ⟨hz, hd⟩
      exact hm.1

/-- Every nonzero point of the unrestricted root closure obeys the reciprocal
Cauchy bound; zero is handled separately. -/
theorem rootClosure_norm_lower {h : ℤ} (hh : 0 ≤ h) {z : ℂ}
    (hz : z ∈ rootClosure h) (hz0 : z ≠ 0) : ((h : ℝ) + 1)⁻¹ ≤ ‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hA : 0 < (h : ℝ) + 1 := by exact_mod_cast (show (0 : ℤ) < h+1 by omega)
  have hi := rootClosure_norm_le hh ((rootClosure_inv_iff h z).mpr hz)
  rw [norm_inv] at hi
  exact (inv_le_comm₀ hp hA).mp hi

/-- The entire real root closure is zero together with the two exact reciprocal
intervals, without a monicity restriction. -/
theorem real_rootClosure_iff {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    (x : ℂ) ∈ rootClosure (h : ℤ) ↔
      x = 0 ∨ (((h : ℝ)+1)⁻¹ ≤ |x| ∧ |x| ≤ (h : ℝ)+1) := by
  have hh0 : (0 : ℤ) ≤ h := by positivity
  have hA : 0 < (h : ℝ)+1 := by positivity
  constructor
  · intro hr
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · right
      have hc0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
      exact ⟨by simpa using rootClosure_norm_lower hh0 hr hc0,
        by simpa using rootClosure_norm_le hh0 hr⟩
  · rintro (rfl | ⟨hlo, hhi⟩)
    · apply subset_closure
      refine ⟨Polynomial.X, Polynomial.X_ne_zero, ?_, by simp⟩
      intro k
      by_cases hk : k = 1
      · subst k; simpa using (show (1 : ℤ) ≤ h by exact_mod_cast hh)
      · simp [Polynomial.coeff_X, Ne.symm hk]
    · rcases lt_trichotomy 1 |x| with hx | hx | hx
      · exact (exterior_real_root_iff hh hx).mpr hhi
      · apply MonicApproximation.monicRootClosure_subset_rootClosure (h : ℤ)
        exact MonicBoundary.unit_circle_subset_monicRootClosure
          (by exact_mod_cast hh) (by simpa using hx.symm)
      · have hp : 0 < |x| := (inv_pos.mpr hA).trans_le hlo
        have hxi : 1 < |x⁻¹| := by
          rw [abs_inv]
          exact (one_lt_inv₀ hp).mpr hx
        have hui : |x⁻¹| ≤ (h : ℝ)+1 := by
          rw [abs_inv]
          exact (inv_le_comm₀ hA hp).mp hlo
        have hir := (exterior_real_root_iff hh hxi).mpr hui
        apply (rootClosure_inv_iff (h : ℤ) (x : ℂ)).mp
        simpa using hir

/-- The same whole-plane real slice is obtained from monic polynomials. -/
theorem real_monicRootClosure_iff {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    (x : ℂ) ∈ MonicApproximation.monicRootClosure (h : ℤ) ↔
      x = 0 ∨ (((h : ℝ)+1)⁻¹ ≤ |x| ∧ |x| ≤ (h : ℝ)+1) :=
  (real_monic_iff_root hh x).trans (real_rootClosure_iff hh x)

end ArithmeticTopology.RealSlice

#print axioms ArithmeticTopology.RealSlice.clipped_digit
#print axioms ArithmeticTopology.RealSlice.real_hasSum_digits
#print axioms ArithmeticTopology.RealSlice.rootClosure_norm_le
#print axioms ArithmeticTopology.RealSlice.exterior_real_monic_iff
#print axioms ArithmeticTopology.RealSlice.exterior_real_root_iff
#print axioms ArithmeticTopology.RealSlice.real_monic_iff_root

#print axioms ArithmeticTopology.RealSlice.rootClosure_norm_lower
#print axioms ArithmeticTopology.RealSlice.real_rootClosure_iff
#print axioms ArithmeticTopology.RealSlice.real_monicRootClosure_iff
