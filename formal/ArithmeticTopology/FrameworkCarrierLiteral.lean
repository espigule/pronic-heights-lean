import ArithmeticTopology.RobustAccess
import ArithmeticTopology.AccessRays
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
open Set Metric
namespace ArithmeticTopology.FrameworkCarrierLiteral
open RobustAccess AccessRays CylinderCarriers

/-- Literal bounded open carrier with uniform perturbation of all five anchors. -/
theorem bounded_robust_carrier {E : Set ℂ} (hE : IsCompact E) {x : ℂ}
    (hx : x∈E) (hx2 : x+2∈E) (hupper : ∀ z∈E,z.im≤x.im)
    {t : ℝ} (ht0 : 0<t) (ht2 : t<2) (hgap : x+(t:ℂ)∉E) :
    ∃ (D : Set ℂ) (b₁ w : ℂ) (η : ℝ),
      Bornology.IsBounded D ∧ IsOpen D ∧ E⊆D ∧ b₁∈E ∧ 0<η ∧
      ∀ A₀ A₁ B₀ B₁ v : ℂ,
        dist A₀ x<η → dist A₁ (x+2)<η → dist B₀ x<η → dist B₁ b₁<η →
        ‖v-w‖<η → CrossingCarrier D A₀ A₁ B₀ B₁ v := by
  obtain ⟨D,b₁,w,η,hD,hED,hb,hη,haccess⟩ :=
    exists_robust_access hE hx hx2 hupper ht0 ht2 hgap
  obtain ⟨R,hR⟩ := hE.isBounded.subset_ball (0:ℂ)
  refine ⟨D ∩ ball 0 R,b₁,w,η,isBounded_ball.subset inter_subset_right,
    hD.inter isOpen_ball,fun z hz => ⟨hED hz,hR hz⟩,hb,hη,?_⟩
  intro A₀ A₁ B₀ B₁ v hA₀ hA₁ hB₀ hB₁ hv
  obtain ⟨h0,h1,h2,ha0,ha1,hb0,hb1⟩ := haccess A₀ A₁ B₀ B₁ v hA₀ hA₁ hB₀ hB₁ hv
  exact crossingCarrier_of_upward_access h0 h1 h2
    (fun z hz=>ha0 z hz.1) (fun z hz=>ha1 z hz.1)
    (fun z hz=>hb0 z hz.1) (fun z hz=>hb1 z hz.1)

end ArithmeticTopology.FrameworkCarrierLiteral
#print axioms ArithmeticTopology.FrameworkCarrierLiteral.bounded_robust_carrier
