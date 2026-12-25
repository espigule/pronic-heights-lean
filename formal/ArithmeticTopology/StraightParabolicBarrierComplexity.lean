import ArithmeticTopology.UniversalShapeFamilies
import ArithmeticTopology.RealizedShapeFamilies

noncomputable section
namespace ArithmeticTopology.StraightParabolicBarrierComplexity
open BarrierFamilies UniversalShapeFamilies RealizedShapeFamilies

/-- Every nonpronic height has literal counted algebraic barriers with bounded
symbolic certificates and three/five explicit nonempty relatively clopen pieces
formed from the same covered open separator. -/
theorem nonpronic_barriers (h:ℕ) (hh:1≤h)
    (hn:¬∃q:ℕ,2≤q∧h=q*(q-1)) :
    HasRealizedFamily (h:ℤ) (exteriorArcBound h) (globalArcBound h)
      (CertifiedDepth h (symbolicDepthBound h)) :=
  realize_family hh (nonpronic_family h hh hn)

theorem ordinary_barriers (h:ℕ) (hh:7≤h)
    (hn:¬∃q:ℕ,2≤q∧h=q*(q-1)) :
    HasRealizedFamily (h:ℤ) 16 32 (CertifiedDepth h 6) := by
  apply realize_family (by omega)
  exact ordinary_family h hh (by rwa [Classification.connectedHeight_nat_iff])

theorem small_barriers {h:ℤ} (hh:h=3∨h=4∨h=5) :
    HasRealizedFamily h 16 32 (CertifiedDepth h.toNat 7) := by
  have hpos:1≤h:=by omega
  have hc:(h.toNat:ℤ)=h:=Int.toNat_of_nonneg (by omega)
  have H:ShapeBarrierFamilies.HasBarrierFamily (h.toNat:ℤ) 16 32 (CertifiedDepth h.toNat 7):=by
    simpa only [hc] using FiniteShapeBarriers.small_family hh
  have R:=realize_family (h:=h.toNat) (by omega) H
  simpa only [hc] using R

theorem binary_barriers : HasRealizedFamily 1 36 72 (CertifiedDepth 1 35) :=
  realize_family (by norm_num:1≤(1:ℕ)) FiniteShapeBarriers.binary_family

end ArithmeticTopology.StraightParabolicBarrierComplexity
#print axioms ArithmeticTopology.StraightParabolicBarrierComplexity.nonpronic_barriers
#print axioms ArithmeticTopology.StraightParabolicBarrierComplexity.ordinary_barriers
#print axioms ArithmeticTopology.StraightParabolicBarrierComplexity.small_barriers
#print axioms ArithmeticTopology.StraightParabolicBarrierComplexity.binary_barriers
