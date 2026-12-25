import ArithmeticTopology.RealizedBarrierFamilies
import ArithmeticTopology.ShapeBarrierFamilies
noncomputable section
open Set
namespace ArithmeticTopology.RealizedShapeFamilies
open AlgebraicArcs BarrierFamilies BarrierClopenPieces AntennaDeformation
open RealizedBarrierFamilies (FamilyAt partitions)

def HasRealizedFamily (h:ℤ) (E G:ℕ) (extra:ℂ→Prop) : Prop :=
  ∃u:Set ℂ,∃outer whole:List Arc, FamilyAt h E G extra u outer whole ∧
    (∀a∈outer,StraightParabolicArcs.HasShape a) ∧
    IsPartition (exteriorPieces (exteriorCore h) u) ∧
    IsPartition (globalPieces (coreClosure h) u)

theorem realize_family {h:ℕ} (hh:1≤h) {E G:ℕ} {extra:ℂ→Prop}
    (H:ShapeBarrierFamilies.HasBarrierFamily (h:ℤ) E G extra) : HasRealizedFamily (h:ℤ) E G extra := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩:=H
  refine ⟨u,outer,whole,⟨hu,hf,hr,hw,hE,hG,fun a ha=>(hdE a ha).1,hdG,heE,heG,hc⟩,
    fun a ha=>(hdE a ha).2,?_⟩
  obtain ⟨z,hz,hzu⟩:=hw
  exact partitions hh hu hf hr hz hzu
end ArithmeticTopology.RealizedShapeFamilies
#print axioms ArithmeticTopology.RealizedShapeFamilies.realize_family
