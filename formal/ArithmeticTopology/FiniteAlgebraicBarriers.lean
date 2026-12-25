import ArithmeticTopology.BarrierFamilies
import ArithmeticTopology.DepthFiniteFamilies

noncomputable section
namespace ArithmeticTopology.FiniteAlgebraicBarriers
open Set AlgebraicArcs BarrierFamilies DepthFiniteFamilies

theorem finite_covered {curves:List (ℝ→ℂ)} {z:ℂ}
    (hz:SymmetricFiniteArcs.Covered curves z) :
    Covered (curves.map ofFinite) z := by
  obtain ⟨γ,hγ,t,ht,he⟩:=hz
  exact ⟨ofFinite γ,List.mem_map.mpr ⟨γ,hγ,rfl⟩,t,ht,he⟩

theorem of_depth_family {h:ℤ} {k bound:ℕ} (hf:HasDepthFamily h k bound) :
    HasBarrierFamily h (4*k) (8*k) (CertifiedDepth h.toNat bound) := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩:=depth_family_curves hf
  refine ⟨u,hu,hf,hr,hw,outer.map ofFinite,whole.map ofFinite,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using hE
  · simpa using hG
  · intro a ha
    obtain ⟨γ,hγ,rfl⟩:=List.mem_map.mp ha
    exact ofFinite_degree (hdE γ hγ)
  · intro a ha
    obtain ⟨γ,hγ,rfl⟩:=List.mem_map.mp ha
    exact ofFinite_degree (hdG γ hγ)
  · intro a ha z hz
    obtain ⟨γ,hγ,rfl⟩:=List.mem_map.mp ha
    obtain ⟨t,ht,rfl⟩:=hz
    exact ⟨(heE γ hγ t ht).1,Or.inl (heE γ hγ t ht).2⟩
  · intro a ha z hz
    obtain ⟨γ,hγ,rfl⟩:=List.mem_map.mp ha
    obtain ⟨t,ht,rfl⟩:=hz
    exact ⟨(heG γ hγ t ht).1,Or.inl (heG γ hγ t ht).2⟩
  · intro z hz
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=hc z hz
    exact ⟨finite_covered h1,finite_covered h2,finite_covered h3,
      finite_covered h4,finite_covered h5,finite_covered h6⟩

theorem binary_family : HasBarrierFamily 1 36 72 (CertifiedDepth 1 35) :=
  of_depth_family DepthFiniteFamilies.binary_family

theorem small_family {h:ℤ} (hh:h=3∨h=4∨h=5) :
    HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 7) :=
  of_depth_family (DepthFiniteFamilies.small_family hh)

theorem medium_family {h:ℤ} (hh:h=8∨h=9∨h=13∨h=14∨h=15∨h=16) :
    HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) :=
  of_depth_family (DepthFiniteFamilies.medium_family hh)

theorem bounded_family {h q:ℤ} (hq:5≤q) (hQ:q≤21)
    (hlo:q^2-2≤h) (hhi:h≤q^2) :
    HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) :=
  of_depth_family (DepthFiniteFamilies.bounded_family h q hq hQ hlo hhi)

end ArithmeticTopology.FiniteAlgebraicBarriers
#print axioms ArithmeticTopology.FiniteAlgebraicBarriers.of_depth_family
#print axioms ArithmeticTopology.FiniteAlgebraicBarriers.binary_family
#print axioms ArithmeticTopology.FiniteAlgebraicBarriers.bounded_family
