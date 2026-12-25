import ArithmeticTopology.HeightTwoClassification
import ArithmeticTopology.DoubleZeroPersistence

/-! Literal height-two active interval and non-real restricted-series limit set. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoActiveTrace
open TribonacciParameter DoubleZeroPersistence

theorem active_iff {r : ℝ} :
    r∈activeParameters 2 ↔ rho⁻¹≤r ∧ r<1 := by
  rw [active_iff_inner_core]
  have hp : 0<rho := lt_trans zero_lt_one rho_bounds.2.2.1
  constructor
  · rintro ⟨hr,hr1,hc⟩
    have hb := HeightTwoClassification.real_core_iff.mp hc
    exact ⟨by simpa only [abs_of_pos hr] using hb.1,hr1⟩
  · rintro ⟨hl,hr⟩
    have hr0 : 0<r := (inv_pos.mpr hp).trans_le hl
    refine ⟨hr0,hr,HeightTwoClassification.real_core_iff.mpr ?_⟩
    simpa only [abs_of_pos hr0] using
      (show rho⁻¹≤r ∧ r≤rho from ⟨hl,hr.le.trans rho_bounds.2.2.1.le⟩)

theorem active_set : activeParameters 2 = Ico rho⁻¹ 1 := by
  ext r
  exact active_iff

theorem nonreal_series_limit_set :
    {r : ℝ | 0<r ∧ r<1 ∧ (r : ℂ)∈closure (nonrealSeriesZeros 2)} =
      Ico rho⁻¹ 1 := by
  ext r
  constructor
  · rintro ⟨hr0,hr1,hc⟩
    exact active_iff.mp ((active_iff_nonreal_series_limit (by norm_num) hr0 hr1).mpr hc)
  · intro hr
    have ha := active_iff.mpr hr
    have hc := (active_iff_inner_core 2 r).mp ha
    exact ⟨hc.1,hc.2.1,(active_iff_nonreal_series_limit (by norm_num) hc.1 hc.2.1).mp ha⟩

end ArithmeticTopology.HeightTwoActiveTrace
#print axioms ArithmeticTopology.HeightTwoActiveTrace.active_iff
#print axioms ArithmeticTopology.HeightTwoActiveTrace.active_set
#print axioms ArithmeticTopology.HeightTwoActiveTrace.nonreal_series_limit_set
