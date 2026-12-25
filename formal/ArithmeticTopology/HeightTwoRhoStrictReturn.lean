import ArithmeticTopology.HeightTwoBufferedBand126
import ArithmeticTopology.HeightTwoStrictPersistence
import ArithmeticTopology.TribonacciParameter

noncomputable section
namespace ArithmeticTopology.HeightTwoRhoStrictReturn
open CentralWords HeightTwoDiamond HeightTwoDiamondTransfer TribonacciParameter

/-- A concrete uniform buffer holds on the entire final rational band,
including both sides of the exact tribonacci parameter. -/
theorem buffered {x:ℝ} (hl:(4708305991:ℝ)/2560000000≤x)
    (hr:x≤(4598217:ℝ)/2500000) :
    ∀s:ℝ×ℝ,diamond s → ∃ds:List ℤ,HeightTwoDiamond.Admissible ds ∧
      0<ds.length ∧ ds.length≤10 ∧ diamondSize (run x s ds)≤1-(1:ℝ)/1000000000000000 := by
  have hx : 0<x := by linarith
  have hrl : ((2500000/4598217:ℚ):ℝ)≤x⁻¹ := by
    have hh := one_div_le_one_div_of_le hx hr
    norm_num [one_div] at hh ⊢
    exact hh
  have hru : x⁻¹≤((2560000000/4708305991:ℚ):ℝ) := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4708305991/2560000000) hl
    norm_num [one_div] at hh ⊢
    exact hh
  have hh := HeightTwoBufferedBand126.returns hrl hru
  simpa only [inv_inv,HeightTwoBufferedReflection.gauge,diamondSize,coord] using hh

/-- The exact algebraic endpoint has genuine positive-length strict returns. -/
theorem strict_return : HeightTwoStrictPersistence.StrictReturnAt rho := by
  have hl : (4708305991:ℝ)/2560000000≤rho := by
    have hh := rho_spec.1
    norm_num [HeightTwoLimitChecker.rhoLo] at hh
    linarith
  have hr : rho≤(4598217:ℝ)/2500000 := rho_bounds.2.1.le
  intro s hs
  obtain ⟨ds,hd,hn,_,hb⟩ := buffered hl hr s hs
  refine ⟨ds,hd,hn,?_⟩
  linarith

end ArithmeticTopology.HeightTwoRhoStrictReturn
#print axioms ArithmeticTopology.HeightTwoRhoStrictReturn.buffered
#print axioms ArithmeticTopology.HeightTwoRhoStrictReturn.strict_return
