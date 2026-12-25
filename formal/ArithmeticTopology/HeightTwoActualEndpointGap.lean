import ArithmeticTopology.HeightTwoEndpointGap
import ArithmeticTopology.HeightTwoEndpointBoundary
import ArithmeticTopology.HeightTwoRhoStrictReturn

noncomputable section
namespace ArithmeticTopology.HeightTwoActualEndpointGap
open CentralWords HeightTwoDiamondTransfer TribonacciParameter

/-- Every finite legal state at the exact endpoint stays a uniform positive
distance from the invariant diamond, measured by its gauge. -/
theorem gap : ∃eps:ℝ, 0<eps ∧ ∀ds:List ℤ,
    HeightTwoDiamond.Admissible ds →
    1+eps≤diamondSize (run rho (1,1) ds) := by
  apply HeightTwoEndpointGap.gap_of_no_strict_entry
  · intro s hs
    obtain ⟨ds,hd,_,he⟩ := HeightTwoRhoStrictReturn.strict_return s hs
    exact ⟨ds,hd,he⟩
  · intro ds hd he
    apply HeightTwoEndpointBoundary.rho_not_interior
    exact HeightTwoStrictPersistence.strict_entry_interior
      (by linarith [rho_bounds.2.2.1]) HeightTwoRhoStrictReturn.strict_return ds hd he

end ArithmeticTopology.HeightTwoActualEndpointGap
#print axioms ArithmeticTopology.HeightTwoActualEndpointGap.gap
