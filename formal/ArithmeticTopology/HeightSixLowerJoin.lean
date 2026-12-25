import ArithmeticTopology.ParameterPersistence
import ArithmeticTopology.WholePlaneGeometry
import Mathlib.Data.Real.Sqrt

/-! The explicit two-digit bridge from the height-six annulus to the compact
parameter interval. All trace and room inequalities are proved exactly. -/
noncomputable section
open Set
open scoped Topology
namespace ArithmeticTopology.HeightSixLowerJoin

/-- The actual admissible two-digit word used in the lower join. -/
def lowerJoinWord : List {d : ℤ // |d| ≤ (6 : ℤ)} :=
  [⟨5, by norm_num⟩, ⟨-5, by norm_num⟩]

/-- Its exact real jet trace, starting from the unit state. -/
theorem lower_join_word_trace (x : ℝ) :
    InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (6 : ℤ)} =>
      InvariantOrbits.realStep x (d.val : ℝ)) lowerJoinWord (1,1) =
      (x^2-5*x+5, 3*x^2-10*x+5) := by
  simp only [lowerJoinWord, InvariantOrbits.run, InvariantOrbits.realStep]
  push_cast
  apply Prod.ext <;> dsimp <;> ring

/-- Exact strict trace estimates on a slightly larger rational interval. -/
theorem lower_join_trace_bounds {x : ℝ} (hl : 66/25 ≤ x) (hu : x ≤ 137/50) :
    |3*x^2-10*x+5| < 1/2 ∧ |4*x^2-15*x+10| < 2 ∧
      x^2+2*x < 13 := by
  have hVL : 0 ≤ (x-66/25)*(3*x+3*(66/25)-10) :=
    mul_nonneg (by linarith) (by linarith)
  have hVU : 0 ≤ (137/50-x)*(3*(137/50)+3*x-10) :=
    mul_nonneg (by linarith) (by linarith)
  have hSL : 0 ≤ (x-66/25)*(4*x+4*(66/25)-15) :=
    mul_nonneg (by linarith) (by linarith)
  have hSU : 0 ≤ (137/50-x)*(4*(137/50)+4*x-15) :=
    mul_nonneg (by linarith) (by linarith)
  have hRU : 0 ≤ (137/50-x)*(137/50+x+2) :=
    mul_nonneg (by linarith) (by linarith)
  refine ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
    abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, by nlinarith⟩

/-- The explicit word enters the actual invariant strip with strict margins. -/
theorem lower_join_trace_entry {x : ℝ} (hl : 66/25 ≤ x) (hu : x ≤ 137/50) :
    |3*x^2-10*x+5| < StripInvariance.tau 6 x x ∧
      |4*x^2-15*x+10| < StripInvariance.sigma 6 x := by
  obtain ⟨hV,hS,hroom⟩ := lower_join_trace_bounds hl hu
  have hx : 0 < x := by linarith
  have ht : (1/2 : ℝ) < StripInvariance.tau 6 x x := by
    unfold StripInvariance.tau
    rw [lt_div_iff₀ (by positivity : 0 < 2*x^2)]
    norm_num
    nlinarith
  have hs : (2 : ℝ) < StripInvariance.sigma 6 x := by
    unfold StripInvariance.sigma
    rw [lt_div_iff₀ (by positivity : 0 < 2*x)]
    norm_num
    linarith
  exact ⟨hV.trans ht, hS.trans hs⟩

/-- A concrete parameter-persistence instance: the two displayed digits prove
planar interior membership throughout the lower rational join. -/
theorem rational_lower_join_mem_interior_core {x : ℝ}
    (hl : 66/25 ≤ x) (hu : x ≤ 137/50) :
    (x : ℂ) ∈ interior (coreClosure (6 : ℤ)) := by
  obtain ⟨hV,hS⟩ := lower_join_trace_entry hl hu
  apply ParameterPersistence.real_jet_trace_entry_interior_core
    (by linarith : 1 < x) 6 (by norm_num)
    (by norm_num; exact (lower_join_trace_bounds hl hu).2.2) lowerJoinWord
  · convert hV.le using 1
    simp only [lowerJoinWord, InvariantOrbits.run, InvariantOrbits.realStep]
    push_cast
    congr 1
    ring
  · convert hS.le using 1
    simp only [lowerJoinWord, InvariantOrbits.run, InvariantOrbits.realStep]
    push_cast
    congr 1
    ring

/-- In particular, the closed interval used in the manuscript is covered. -/
theorem lower_join_mem_interior_core {x : ℝ}
    (hl : Real.sqrt 7 ≤ x) (hu : x ≤ 137/50) :
    (x : ℂ) ∈ interior (coreClosure (6 : ℤ)) := by
  apply rational_lower_join_mem_interior_core _ hu
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 7 by norm_num)
  have hp := Real.sqrt_nonneg (7 : ℝ)
  nlinarith

/-- The proved annulus and explicit lower join leave no real-parameter gap. -/
theorem one_to_join_mem_interior_core {x : ℝ} (hl : 1 < x) (hu : x ≤ 137/50) :
    (x : ℂ) ∈ interior (coreClosure (6 : ℤ)) := by
  by_cases hj : 66/25 ≤ x
  · exact rational_lower_join_mem_interior_core hj hu
  · have hx : 0 < x := by linarith
    have hnorm : ‖(x : ℂ)‖ = x := by
      simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
    apply WholePlaneGeometry.annulus_mem_interior_core (h := 6) (by norm_num)
    · rw [hnorm]
      norm_num
      nlinarith [sq_nonneg (x-1)]
    · rw [hnorm]
      norm_num
      have hu' : 0 ≤ (66/25-x)*(66/25+x) := mul_nonneg (by linarith) (by linarith)
      nlinarith

/-- Inversion transfers the explicit join to its inner reciprocal interval. -/
theorem reciprocal_join_mem_interior_core {x : ℝ}
    (hl : 50/137 ≤ x) (hu : x < 1) :
    (x : ℂ) ∈ interior (coreClosure (6 : ℤ)) := by
  have hx : 0 < x := by linarith
  have hxi : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr hu
  have hxiu : x⁻¹ ≤ 137/50 := by
    rw [inv_le_comm₀ hx (by norm_num : (0 : ℝ) < 137/50)]
    norm_num
    exact hl
  have hi := one_to_join_mem_interior_core hxi hxiu
  have hn : coreClosure (6 : ℤ) ∈ 𝓝 ((x : ℂ)⁻¹) := by
    simpa only [Complex.ofReal_inv] using mem_interior_iff_mem_nhds.mp hi
  have hc : ContinuousAt (fun z : ℂ => z⁻¹) (x : ℂ) :=
    continuousAt_inv₀ (by exact_mod_cast hx.ne')
  apply mem_interior_iff_mem_nhds.mpr
  have he : (fun z : ℂ => z⁻¹) ⁻¹' coreClosure (6 : ℤ) = coreClosure (6 : ℤ) := by
    ext z
    exact coreClosure_inv_iff (6 : ℤ) z
  simpa only [he] using hc.preimage_mem_nhds hn

/-- A closed positive reciprocal interval lies in the actual planar core
interior; the unit-circle point is included. -/
theorem positive_reciprocal_join_mem_interior_core {x : ℝ}
    (hl : 50/137 ≤ x) (hu : x ≤ 137/50) :
    (x : ℂ) ∈ interior (coreClosure (6 : ℤ)) := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact reciprocal_join_mem_interior_core hl hx
  · subst x
    exact WholePlaneGeometry.unit_circle_mem_interior_core (h := 6) (by norm_num) (by simp)
  · exact one_to_join_mem_interior_core hx hu

end ArithmeticTopology.HeightSixLowerJoin

#print axioms ArithmeticTopology.HeightSixLowerJoin.lower_join_word_trace
#print axioms ArithmeticTopology.HeightSixLowerJoin.lower_join_trace_bounds
#print axioms ArithmeticTopology.HeightSixLowerJoin.lower_join_trace_entry
#print axioms ArithmeticTopology.HeightSixLowerJoin.rational_lower_join_mem_interior_core
#print axioms ArithmeticTopology.HeightSixLowerJoin.lower_join_mem_interior_core
#print axioms ArithmeticTopology.HeightSixLowerJoin.one_to_join_mem_interior_core
#print axioms ArithmeticTopology.HeightSixLowerJoin.reciprocal_join_mem_interior_core
#print axioms ArithmeticTopology.HeightSixLowerJoin.positive_reciprocal_join_mem_interior_core
