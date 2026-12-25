import ArithmeticTopology.ConnectedHeightAttachments
import ArithmeticTopology.ExteriorAntennaCriterion
import ArithmeticTopology.ExteriorAntennaPartition

noncomputable section
namespace ArithmeticTopology.ConnectedExteriorAttachments
open ConnectedHeightAttachments AntennaDeformation ExteriorAntennaGeometry

theorem positive_trace {q:ℕ} (hq:2≤q) (x:ℝ) (hx:1<x) :
    (x:ℂ)∈coreClosure (height q:ℤ) ↔ x≤endpoint q := by
  have hs:=exterior_real_core_iff hq (x:=x) (by rw [abs_of_pos (by linarith)];exact hx.le)
  simpa only [abs_of_pos (by linarith : 0<x)] using hs

theorem core_properties {q:ℕ} (hq:2≤q) :
    IsConnected (exteriorCore (height q:ℤ)) ∧
    LocallyConnectedSpace (exteriorCore (height q:ℤ)) ∧
    ExteriorAntennaGeometry.IsStrongDeformationRetract
      (exteriorCore (height q:ℤ)) (exteriorRoots (height q:ℤ)) :=
  ⟨ExteriorAntennaCriterion.connected (height_pos hq) (endpoint_gt_one hq) (positive_trace hq),
    ExteriorAntennaCriterion.locallyConnected (height_pos hq) (endpoint_gt_one hq) (positive_trace hq),
    ExteriorAntennaGeometry.strong_deformation (height_pos hq) (endpoint_gt_one hq) (positive_trace hq)⟩

theorem partition {q:ℕ} (hq:2≤q) :
    exteriorRoots (height q:ℤ) = exteriorCore (height q:ℤ) ∪
      leftAntenna (height q) (endpoint q) ∪ rightAntenna (height q) (endpoint q) ∧
    Disjoint (exteriorCore (height q:ℤ)) (leftAntenna (height q) (endpoint q)) ∧
    Disjoint (exteriorCore (height q:ℤ)) (rightAntenna (height q) (endpoint q)) ∧
    Disjoint (leftAntenna (height q) (endpoint q)) (rightAntenna (height q) (endpoint q)) :=
  disjoint_partition (height_pos hq) (endpoint_gt_one hq) (positive_trace hq)

end ArithmeticTopology.ConnectedExteriorAttachments
#print axioms ArithmeticTopology.ConnectedExteriorAttachments.positive_trace
#print axioms ArithmeticTopology.ConnectedExteriorAttachments.core_properties
#print axioms ArithmeticTopology.ConnectedExteriorAttachments.partition
