import ArithmeticTopology.SeparatedRootPredicate
import ArithmeticTopology.UniformPrefix
import ArithmeticTopology.GeometricInputs
import Mathlib.Topology.MetricSpace.Thickening

/-! A compact disk locus cannot split away from the unit circle if each
isolated compact root predicate is ruled out by finite-prefix connectivity. -/
noncomputable section
open Set Metric
namespace ArithmeticTopology.CompactDiskConnected
open CoefficientAddresses SeparatedRootPredicate

/-- The finite-prefix conclusion suffices to connect the actual compact
parameter locus to its unit-circle boundary. -/
theorem connected_of_prefix_root_obstruction {h : ℕ} {S : Set ℂ}
    (hS : IsCompact S) (hbound : ∀ z ∈ S, ‖z‖ ≤ 1)
    (hcircle : {z : ℂ | ‖z‖=1} ⊆ S)
    (hroot : ∀ z : ℂ, ‖z‖ < 1 → (z ∈ S ↔ ∃ a : Address h, F h a z=0))
    (hprefix : ∀ K : Set ℂ, (∀ z ∈ K, ‖z‖ < 1) →
      (∃ N : ℕ, ∀ a b : Address h, SamePrefix N a b →
        (a ∈ hasRootIn h K ↔ b ∈ hasRootIn h K)) →
      ∀ a : Address h, a ∉ hasRootIn h K) : IsConnected S := by
  have hside (U V : Set ℂ) (hU : IsClosed U) (_hV : IsClosed V)
      (hcover : S ⊆ U ∪ V) (hdisj : Disjoint U V)
      (hcU : {z : ℂ | ‖z‖=1} ⊆ U) : S ⊆ U := by
    intro z hz
    by_contra hzU
    have hzV : z ∈ V := (hcover hz).resolve_left hzU
    let A := S ∩ V
    have hA : IsCompact A := hS.inter_right _hV
    have hAunit : ∀ w ∈ A, ‖w‖ < 1 := by
      intro w hw
      apply lt_of_le_of_ne (hbound w hw.1)
      intro he
      exact Set.disjoint_left.mp hdisj (hcU he) hw.2
    have hAO : A ⊆ ball (0 : ℂ) 1 ∩ Uᶜ := by
      intro w hw
      refine ⟨by simpa using hAunit w hw,?_⟩
      exact fun hwU => Set.disjoint_left.mp hdisj hwU hw.2
    obtain ⟨δ,hδ,hKsub⟩ := hA.exists_cthickening_subset_open
      (isOpen_ball.inter hU.isOpen_compl) hAO
    let K := cthickening δ A
    have hK : IsCompact K := hA.cthickening
    have hKunit : ∀ w ∈ K, ‖w‖ < 1 := fun w hw => by
      simpa using (hKsub hw).1
    have hinside : ∀ a : Address h, ∀ w ∈ K, F h a w=0 → w ∈ interior K := by
      intro a w hw hfw
      have hwS := (hroot w (hKunit w hw)).mpr ⟨a,hfw⟩
      have hwV : w ∈ V := (hcover hwS).resolve_left (hKsub hw).2
      exact thickening_subset_interior_cthickening δ A
        (self_subset_thickening hδ A ⟨hwS,hwV⟩)
    have hclopen := hasRootIn_isClopen hK hKunit hinside
    obtain ⟨a,hfa⟩ := (hroot z (hAunit z ⟨hz,hzV⟩)).mp hz
    apply hprefix K hKunit (UniformPrefix.clopen_samePrefix hclopen) a
    exact ⟨z,self_subset_cthickening A ⟨hz,hzV⟩,hfa⟩
  refine ⟨⟨1,hcircle (by simp)⟩,?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hS.isClosed).mpr
  intro U V hU hV hcover hdisj
  have hccover : {z : ℂ | ‖z‖=1} ⊆ U ∪ V := hcircle.trans hcover
  have hcdisj : {z : ℂ | ‖z‖=1} ∩ (U ∩ V) = ∅ := by
    rw [hdisj.inter_eq,inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
    GeometricInputs.unit_circle_isConnected.isPreconnected U V hU hV hccover hcdisj with hcU | hcV
  · exact Or.inl (hside U V hU hV hcover hdisj hcU)
  · exact Or.inr (hside V U hV hU (by simpa only [union_comm] using hcover) hdisj.symm hcV)

end ArithmeticTopology.CompactDiskConnected
#print axioms ArithmeticTopology.CompactDiskConnected.connected_of_prefix_root_obstruction
