import ArithmeticTopology.HeightTwoCoreInterval
import ArithmeticTopology.HeightTwoReturn
import ArithmeticTopology.ParameterConnectedness
import ArithmeticTopology.WholePlaneLocalConnectedness

/-! The exact reciprocal real trace and actual connectedness at height two. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoClassification
open TribonacciParameter

private theorem return_below_rho (x : ℝ) (hl : (433:ℝ)/250 ≤ x) (hr : x < rho) :
    HeightTwoDiamondOrbit.ReturnAt x := by
  apply HeightTwoReturn.return_at
  · norm_num
    exact hl
  · norm_num
    exact le_trans hr.le rho_bounds.2.1.le

theorem positive_core_interval {x : ℝ} (hl : rho⁻¹ ≤ x) (hr : x ≤ rho) :
    (x:ℂ) ∈ coreClosure 2 :=
  HeightTwoCoreInterval.positive_core_interval return_below_rho hl hr

/-- The height-two core has exactly the two closed reciprocal real intervals. -/
theorem real_core_iff {x : ℝ} :
    (x:ℂ) ∈ coreClosure 2 ↔ rho⁻¹ ≤ |x| ∧ |x| ≤ rho := by
  constructor
  · intro hc
    have hx0 : x ≠ 0 := by
      intro he
      subst x
      exact Classification.zero_not_mem_core (by norm_num) hc
    have hp : 0 < |x| := abs_pos.mpr hx0
    have hrp : 0 < rho := lt_trans (by norm_num) rho_bounds.2.2.1
    have hci : ((x⁻¹:ℝ):ℂ) ∈ coreClosure 2 := by
      simpa only [Complex.ofReal_inv] using (coreClosure_inv_iff 2 (x:ℂ)).mpr hc
    have hi := TribonacciParameter.real_core_abs_le hci
    rw [abs_inv] at hi
    exact ⟨(inv_le_comm₀ hp hrp).mp hi,TribonacciParameter.real_core_abs_le hc⟩
  · intro hx
    have ha := positive_core_interval hx.1 hx.2
    rcases le_total 0 x with hp | hn
    · simpa only [abs_of_nonneg hp] using ha
    · have hm := RootSymmetry.core_neg_mem ha
      simpa only [abs_of_nonpos hn,Complex.ofReal_neg,neg_neg] using hm

theorem core_connected : IsConnected (coreClosure 2) := by
  apply ParameterConnectedness.core_connected_of_real_trace (h:=2) (by norm_num)
    rho_bounds.2.2.1.le
  intro x hx
  norm_num only [Nat.cast_ofNat]
  rw [real_core_iff]
  have hl : rho⁻¹ ≤ |x| :=
    le_trans (inv_lt_one_of_one_lt₀ rho_bounds.2.2.1).le hx
  simp only [hl,true_and]


/-- The same exact trace also supplies actual local connectedness. -/
theorem core_locallyConnected : LocallyConnectedSpace (coreClosure 2) := by
  apply WholePlaneLocalConnectedness.core_locallyConnected_of_real_trace (h:=2)
    (by norm_num) rho_bounds.2.2.1.le
  intro x hx
  norm_num only [Nat.cast_ofNat]
  rw [real_core_iff]
  have hl : rho⁻¹ ≤ |x| :=
    le_trans (inv_lt_one_of_one_lt₀ rho_bounds.2.2.1).le hx
  simp only [hl,true_and]

end ArithmeticTopology.HeightTwoClassification
#print axioms ArithmeticTopology.HeightTwoClassification.positive_core_interval
#print axioms ArithmeticTopology.HeightTwoClassification.real_core_iff
#print axioms ArithmeticTopology.HeightTwoClassification.core_connected
#print axioms ArithmeticTopology.HeightTwoClassification.core_locallyConnected
