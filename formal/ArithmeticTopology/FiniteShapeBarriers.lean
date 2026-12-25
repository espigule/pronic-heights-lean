import ArithmeticTopology.ShapeBarrierFamilies
import ArithmeticTopology.DepthFiniteFamilies
noncomputable section
namespace ArithmeticTopology.FiniteShapeBarriers
open Set BoundedEscapeChecker FiniteArcAlgebra FiniteArcInventory
open SymmetricFiniteArcs FiniteSymbolicDepth DepthFiniteFamilies

theorem depth_family_curves {h : ℤ} {k bound : ℕ} (hf : HasDepthFamily h k bound) :
    ∃u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
      u⊆{z:ℂ | 1<z.re} ∧ (∃z∈coreClosure h,z∈u) ∧
      ∃outer inner : List (ℝ→ℂ), outer.length≤4*k ∧ inner.length≤8*k ∧
        (∀γ∈outer,HasDegreeArc γ 2 ∧ StraightParabolicArcs.HasShape (AlgebraicArcs.ofFinite γ)) ∧ (∀γ∈inner,HasDegreeArc γ 4) ∧
        (∀γ∈outer,∀t∈Icc (0:ℝ) 1,γ t∉coreClosure h ∧ HasSymbolicDepth h.toNat bound (γ t)) ∧
        (∀γ∈inner,∀t∈Icc (0:ℝ) 1,γ t∉coreClosure h ∧ HasSymbolicDepth h.toNat bound (γ t)) ∧
        (∀z∈frontier u,Covered outer z ∧ Covered outer (-z) ∧
          Covered inner z ∧ Covered inner (-z) ∧ Covered inner z⁻¹ ∧ Covered inner (-(z⁻¹))) := by
  obtain ⟨hh,arcs,hnum,hvalid,hext,hdepth,u,hu,hf,hr,hw,hcover⟩ := hf
  have hex : ∀a∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=arcX a t → z.im^2=arcT a t → z∉coreClosure h :=
    fun _ ha _ ht _ hx hT=>depth_excluded hh hdepth ha ht hx hT
  refine ⟨u,hu,hf,hr,hw,exteriorCurves arcs,globalCurves arcs,?_,?_,
    fun _ hγ=>⟨exterior_degree hvalid hγ,StraightParabolicArcs.finite_exterior_shape hvalid hγ⟩,fun _ hγ=>global_degree hvalid hext hγ,
    fun _ hγ _ ht=>⟨exterior_excluded hvalid hex hγ ht,exterior_depth hvalid hdepth hγ ht⟩,
    fun _ hγ _ ht=>⟨global_excluded hvalid hex hγ ht,global_depth hvalid hdepth hγ ht⟩,?_⟩
  · rw [exterior_count]
    exact Nat.mul_le_mul_left 4 hnum
  · rw [global_count]
    exact Nat.mul_le_mul_left 8 hnum
  · intro z hz
    obtain ⟨a,ha,t,ht,hx,hT⟩ := hcover z hz
    have hc := trace_covered ha ht hx hT
    have hn := negative_covered hc
    refine ⟨hc,hn,exterior_global_covered hc,exterior_global_covered hn,inverse_covered hc,?_⟩
    simpa using inverse_covered hn

open AlgebraicArcs BarrierFamilies

theorem finite_covered {curves:List (ℝ→ℂ)} {z:ℂ}
    (hz:SymmetricFiniteArcs.Covered curves z) :
    BarrierFamilies.Covered (curves.map ofFinite) z := by
  obtain ⟨γ,hγ,t,ht,he⟩:=hz
  exact ⟨ofFinite γ,List.mem_map.mpr ⟨γ,hγ,rfl⟩,t,ht,he⟩

theorem of_depth_family {h:ℤ} {k bound:ℕ} (hf:HasDepthFamily h k bound) :
    ShapeBarrierFamilies.HasBarrierFamily h (4*k) (8*k) (CertifiedDepth h.toNat bound) := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩:=depth_family_curves hf
  refine ⟨u,hu,hf,hr,hw,outer.map ofFinite,whole.map ofFinite,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa using hE
  · simpa using hG
  · intro a ha
    obtain ⟨γ,hγ,rfl⟩:=List.mem_map.mp ha
    exact ⟨ofFinite_degree (hdE γ hγ).1,(hdE γ hγ).2⟩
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

theorem binary_family : ShapeBarrierFamilies.HasBarrierFamily 1 36 72 (CertifiedDepth 1 35) :=
  of_depth_family DepthFiniteFamilies.binary_family

theorem small_family {h:ℤ} (hh:h=3∨h=4∨h=5) :
    ShapeBarrierFamilies.HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 7) :=
  of_depth_family (DepthFiniteFamilies.small_family hh)

theorem medium_family {h:ℤ} (hh:h=8∨h=9∨h=13∨h=14∨h=15∨h=16) :
    ShapeBarrierFamilies.HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) :=
  of_depth_family (DepthFiniteFamilies.medium_family hh)

theorem bounded_family {h q:ℤ} (hq:5≤q) (hQ:q≤21)
    (hlo:q^2-2≤h) (hhi:h≤q^2) :
    ShapeBarrierFamilies.HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) :=
  of_depth_family (DepthFiniteFamilies.bounded_family h q hq hQ hlo hhi)


end ArithmeticTopology.FiniteShapeBarriers
#print axioms ArithmeticTopology.FiniteShapeBarriers.of_depth_family
