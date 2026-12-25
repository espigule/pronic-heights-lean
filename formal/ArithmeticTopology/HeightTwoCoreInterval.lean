import ArithmeticTopology.WholePlaneGeometry
import ArithmeticTopology.TribonacciParameter
import ArithmeticTopology.HeightTwoTribonacciEntry
import ArithmeticTopology.HeightTwoDiamondOrbit
import ArithmeticTopology.DoubleZeroPersistence

/-! Actual height-two interval membership from the verified entry dynamics
and the explicit diamond return property. The finite return cover is supplied
in HeightTwoClassification. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoCoreInterval
open TribonacciParameter DoubleZeroPersistence

private theorem small_exterior_core {x : ℝ} (hx : 1 < x) (hu : x ≤ 433/250) :
    (x:ℂ) ∈ coreClosure 2 := by
  apply interior_subset
  apply WholePlaneGeometry.annulus_mem_interior_core (h:=2) (by norm_num)
  · simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_num
    nlinarith
  · simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    norm_num
    nlinarith

private theorem interior_double_zero
    (hreturn : ∀ x : ℝ, (433:ℝ)/250 ≤ x → x < rho → HeightTwoDiamondOrbit.ReturnAt x)
    {r : ℝ} (hl : rho⁻¹ < r) (hr : r < 1) : r ∈ doubleZeroParameters 2 := by
  have hp : 0 < rho := lt_trans (by norm_num) rho_bounds.2.2.1
  have hr0 : 0 < r := lt_trans (inv_pos.mpr hp) hl
  have hx : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr
  have hu : r⁻¹ < rho := (inv_lt_comm₀ hr0 hp).mpr hl
  by_cases hb : r⁻¹ ≤ 433/250
  · apply active_subset_double_zero (h:=2) (by norm_num)
    exact ⟨hr0,hr,by simpa only [Complex.ofReal_inv] using small_exterior_core hx hb⟩
  · have hlow : (433:ℝ)/250 ≤ r⁻¹ := (lt_of_not_ge hb).le
    obtain ⟨d,hd,hv,hder⟩ := HeightTwoDiamondOrbit.of_entry hx
      (le_trans hu.le rho_bounds.2.2.2.le) (hreturn _ hlow hu)
      (HeightTwoTribonacciEntry.entry rho_spec.2.2 rho_spec.1 rho_spec.2.1 hlow hu)
    have he : RootSeries.integerDigitFunction d =
        Continuation.complexDigitFunction (fun n => (d n : ℝ)) := by
      funext z
      simp [RootSeries.integerDigitFunction,Continuation.complexDigitFunction]
    refine ⟨hr0,hr,d,hd,?_,?_⟩
    · rw [he]
      simpa only [inv_inv] using hv
    · rw [he]
      simpa only [inv_inv] using hder

private theorem interval_active
    (hreturn : ∀ x : ℝ, (433:ℝ)/250 ≤ x → x < rho → HeightTwoDiamondOrbit.ReturnAt x)
    {r : ℝ} (hl : rho⁻¹ ≤ r) (hr : r < 1) : r ∈ activeParameters 2 := by
  have hlo : 0 < rho⁻¹ := inv_pos.mpr (lt_trans (by norm_num) rho_bounds.2.2.1)
  apply double_zero_interval_subset_active (h:=2) (by norm_num)
    (inv_lt_one_of_one_lt₀ rho_bounds.2.2.1)
    (fun s hs => interior_double_zero hreturn hs.1 hs.2)
  exact ⟨⟨hl,hr.le⟩,⟨lt_of_lt_of_le hlo hl,hr⟩⟩

/-- Entry, finite diamond returns, and interval persistence give the complete
closed positive reciprocal interval, including both Tribonacci endpoints. -/
theorem positive_core_interval
    (hreturn : ∀ x : ℝ, (433:ℝ)/250 ≤ x → x < rho → HeightTwoDiamondOrbit.ReturnAt x)
    {x : ℝ} (hl : rho⁻¹ ≤ x) (hr : x ≤ rho) : (x:ℂ) ∈ coreClosure 2 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact ((active_iff_inner_core 2 x).mp (interval_active hreturn hl hx)).2.2
  · subst x
    exact GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)
  · have hx0 : 0 < x := by linarith
    have hp : 0 < rho := lt_trans (by norm_num) rho_bounds.2.2.1
    have hi0 : rho⁻¹ ≤ x⁻¹ := (inv_le_inv₀ hp hx0).mpr hr
    have hi1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    have ha := interval_active hreturn hi0 hi1
    simpa only [Complex.ofReal_inv,inv_inv] using ha.2.2

end ArithmeticTopology.HeightTwoCoreInterval
#print axioms ArithmeticTopology.HeightTwoCoreInterval.positive_core_interval
