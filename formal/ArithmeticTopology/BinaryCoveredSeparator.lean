import ArithmeticTopology.BinaryArcCoverage
import ArithmeticTopology.CoveredGraphSeparator

noncomputable section
namespace ArithmeticTopology.BinaryCoveredSeparator
open Set BoundedEscapeChecker BinarySeparatorGeometry FiniteArcInventory GraphSeparatorGeometry
open BinaryArcCoverage CoveredGraphSeparator

theorem binary_covered : HasCoveredRightSeparator 1 binaryArcs := by
  refine ⟨rightRegion,region_isOpen leftGraph_continuous continuous_const _,?_,?_,?_,
    (fun _ hz=>frontier_covered hz)⟩
  · apply Set.disjoint_left.mpr
    intro z hz hc
    obtain ⟨arc,ha,t,ht,hx,hT⟩ := frontier_covered hz
    exact binary_excluded ha ht hx hT hc
  · intro z hz
    exact (BinaryRightSeparator.leftGraph_gt_one (sq_nonneg _) hz.1.le).trans hz.2.1
  · obtain ⟨c,hc,hlo,hhi,hL,hR⟩ := PolynomialWitness2.exists_core_in_region
    refine ⟨c,hc,?_,?_,hR⟩
    · linarith
    · rwa [leftGraph_piece2 hlo hhi]

end ArithmeticTopology.BinaryCoveredSeparator
