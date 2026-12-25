import ArithmeticTopology.ExteriorAntennaCriterion
import ArithmeticTopology.ExteriorAntennaPartition
import ArithmeticTopology.HeightTwoClassification

noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoExteriorAttachments
open TribonacciParameter AntennaDeformation ExteriorAntennaGeometry

theorem positive_trace (x:ℝ) (hx:1<x) : (x:ℂ)∈coreClosure 2 ↔ x≤rho := by
  rw [HeightTwoClassification.real_core_iff,abs_of_pos (by linarith)]
  exact and_iff_right ((inv_lt_one_of_one_lt₀ rho_bounds.2.2.1).le.trans hx.le)

theorem core_properties : IsConnected (exteriorCore 2) ∧
    LocallyConnectedSpace (exteriorCore 2) ∧
    IsStrongDeformationRetract (exteriorCore 2) (exteriorRoots 2) :=
  ⟨ExteriorAntennaCriterion.connected (h:=2) (by norm_num) rho_bounds.2.2.1 positive_trace,
    ExteriorAntennaCriterion.locallyConnected (h:=2) (by norm_num) rho_bounds.2.2.1 positive_trace,
    strong_deformation (h:=2) (by norm_num) rho_bounds.2.2.1 positive_trace⟩

theorem partition : exteriorRoots 2 = exteriorCore 2 ∪
      Complex.ofReal '' Ico (-3) (-rho) ∪ Complex.ofReal '' Ioc rho 3 ∧
    Disjoint (exteriorCore 2) (Complex.ofReal '' Ico (-3) (-rho)) ∧
    Disjoint (exteriorCore 2) (Complex.ofReal '' Ioc rho 3) ∧
    Disjoint (Complex.ofReal '' Ico (-3) (-rho)) (Complex.ofReal '' Ioc rho 3) := by
  simpa only [leftAntenna,rightAntenna,Nat.cast_ofNat,show -(2:ℝ)-1= -3 by norm_num,
    show (2:ℝ)+1=3 by norm_num] using
    disjoint_partition (h:=2) (by norm_num) rho_bounds.2.2.1 positive_trace

end ArithmeticTopology.HeightTwoExteriorAttachments
#print axioms ArithmeticTopology.HeightTwoExteriorAttachments.positive_trace
#print axioms ArithmeticTopology.HeightTwoExteriorAttachments.core_properties
#print axioms ArithmeticTopology.HeightTwoExteriorAttachments.partition
