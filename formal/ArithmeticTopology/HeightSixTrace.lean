import ArithmeticTopology.CompactBandCone
import ArithmeticTopology.BandEntryData
import ArithmeticTopology.TerminalInterval
import ArithmeticTopology.HeightSixLowerJoin

/-! Full height-six positive core membership, through actual finite entry,
bounded integer orbits, complex double zeros and interval persistence. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixTrace
open CentralWords TerminalRenewal TerminalWedge TerminalBounds
open TerminalDoubleZero DoubleZeroPersistence FiniteEntryOrbit

theorem compact_double_zero {x : ℝ} (hl : (137:ℝ)/50 ≤ x)
    (hr : x ≤ 2999/1000) : HasIntegerDoubleZero x := by
  obtain ⟨ds,hd,hp,hv⟩ := BandEntryData.compact_entry hl hr
  have he : HasBoundedOrbit x (run x (1,1) ds) := by
    obtain ⟨states,digits,hzero,hbound,hadm,hstep⟩ :=
      CompactBandCone.rectangle_bounded_orbit hl hr _ ⟨hp.le,hv.le⟩
    exact ⟨32658,states,digits,hzero,hbound,hadm,hstep⟩
  exact complex_double_zero (by linarith) (prepend x (1,1) ds hd he)

theorem joined_double_zero {x : ℝ} (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3) :
    HasIntegerDoubleZero x := by
  by_cases hc : x ≤ 2999/1000
  · exact compact_double_zero hl hc
  · exact TerminalInterval.terminal_double_zeros (by linarith) hr

theorem upper_reciprocal_double_zeros {r : ℝ}
    (hl : (1:ℝ)/3 ≤ r) (hr : r ≤ 50/137) : r ∈ doubleZeroParameters 6 := by
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hxlow : (137:ℝ)/50 ≤ r⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hr0).mpr
    linarith
  have hxhigh : r⁻¹ ≤ (3:ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hr0).mpr
    linarith
  obtain ⟨d,hd,hv,hder⟩ := joined_double_zero hxlow hxhigh
  have he : RootSeries.integerDigitFunction d =
      Continuation.complexDigitFunction (fun n => (d n : ℝ)) := by
    funext z
    simp [RootSeries.integerDigitFunction,Continuation.complexDigitFunction]
  refine ⟨hr0,hr1,d,fun n => abs_le.mpr (hd n),?_,?_⟩
  · rw [he]
    simpa only [inv_inv] using hv
  · rw [he]
    simpa only [inv_inv] using hder

/-- Every real parameter from1/3 up to1 is an actual height-six double zero. -/
theorem positive_double_zeros {r : ℝ} (hl : (1:ℝ)/3 ≤ r) (hr : r < 1) :
    r ∈ doubleZeroParameters 6 := by
  by_cases hc : r ≤ 50/137
  · exact upper_reciprocal_double_zeros hl hc
  · apply active_subset_double_zero (by norm_num : 1≤6)
    apply (active_iff_inner_core 6 r).mpr
    refine ⟨by linarith,hr,?_⟩
    exact interior_subset
      (HeightSixLowerJoin.reciprocal_join_mem_interior_core (by linarith) hr)

/-- The persistence theorem includes the lower endpoint of the full interval. -/
theorem positive_active {r : ℝ} (hl : (1:ℝ)/3 ≤ r) (hr : r < 1) :
    r ∈ activeParameters 6 := by
  apply double_zero_interval_subset_active (by norm_num : 1≤6)
    (by norm_num : (1:ℝ)/3 < 1)
    (fun s hs => positive_double_zeros hs.1.le hs.2)
  exact ⟨⟨hl,hr.le⟩,by constructor <;> linarith⟩

/-- The complete closed reciprocal positive interval is in the actual core,
including the unit circle and both terminal endpoints. -/
theorem positive_core_interval {x : ℝ} (hl : (1:ℝ)/3 ≤ x) (hr : x ≤ 3) :
    (x:ℂ) ∈ coreClosure 6 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact ((active_iff_inner_core 6 x).mp (positive_active hl hx)).2.2
  · subst x
    exact GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)
  · have hx0 : 0 < x := by linarith
    have hi0 : (1:ℝ)/3 ≤ x⁻¹ := by
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hx0).mpr
      linarith
    have hi1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    have ha := positive_active hi0 hi1
    simpa only [Complex.ofReal_inv,inv_inv] using ha.2.2

end ArithmeticTopology.HeightSixTrace
#print axioms ArithmeticTopology.HeightSixTrace.compact_double_zero
#print axioms ArithmeticTopology.HeightSixTrace.joined_double_zero
#print axioms ArithmeticTopology.HeightSixTrace.upper_reciprocal_double_zeros
#print axioms ArithmeticTopology.HeightSixTrace.positive_double_zeros
#print axioms ArithmeticTopology.HeightSixTrace.positive_active
#print axioms ArithmeticTopology.HeightSixTrace.positive_core_interval
