import ArithmeticTopology.CylinderPrefix
import ArithmeticTopology.SeparatedRootPredicate
import Mathlib.Topology.MetricSpace.Thickening

/-! Connected compact root unions inside a fixed coefficient cylinder. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.CylinderRootUnion
open CoefficientAddresses UniformPrefix SeparatedRootPredicate

def rootUnion {h : ℕ} (C : Set (Address h)) (K : Set ℂ) : Set ℂ :=
  {z | z∈K ∧ ∃a∈C,F h a z=0}

theorem rootUnion_isCompact {h : ℕ} {C : Set (Address h)} {K : Set ℂ}
    (hC : IsCompact C) (hK : IsCompact K) (hunit : ∀z∈K,‖z‖<1) :
    IsCompact (rootUnion C K) := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : C × K → ℂ := fun p => F h p.1 p.2
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (F_joint_continuousAt (h := h) (p.1 : Address h) (z := (p.2 : ℂ)) (hunit p.2 p.2.property)).comp
      (f := fun p : C × K => ((p.1 : Address h),(p.2 : ℂ)))
      (((continuous_subtype_val.comp (continuous_fst : Continuous (fun p : C × K => p.1))).continuousAt).prodMk
        ((continuous_subtype_val.comp (continuous_snd : Continuous (fun p : C × K => p.2))).continuousAt))
  have he : rootUnion C K = (fun p : C × K => (p.2 : ℂ)) '' (g ⁻¹' {0}) := by
    ext z
    constructor
    · rintro ⟨hz,a,ha,hf⟩
      exact ⟨(⟨a,ha⟩,⟨z,hz⟩),hf,rfl⟩
    · rintro ⟨⟨a,w⟩,hf,rfl⟩
      exact ⟨w.property,a,a.property,hf⟩
  rw [he]
  exact (isClosed_singleton.preimage hg).isCompact.image
    (continuous_subtype_val.comp continuous_snd)

theorem restricted_root_predicate_isClopen {h : ℕ} {C : Set (Address h)}
    (hC : IsClopen C) {K : Set ℂ} (hK : IsCompact K)
    (hunit : ∀z∈K,‖z‖<1)
    (hinside : ∀a∈C,∀z∈K,F h a z=0 → z∈interior K) :
    IsClopen (C ∩ hasRootIn h K) := by
  refine ⟨hC.1.inter (hasRootIn_isClosed hK hunit),?_⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro a ⟨ha,z,hz,hfz⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (hinside a ha z hz hfz))
  obtain ⟨r,hr,hrε,hunitr,hboundary⟩ :=
    RootSeries.exists_isolating_ball (digits h a) (digits_bound h a) (hunit z hz) hε
  have hf := RootSeries.integerDigitFunction_differentiableOn (digits h a) (digits_bound h a)
  obtain ⟨δ,hδ,hstable⟩ := RootSeries.uniform_zero_stability hr
    (hf.continuousOn.mono hunitr) hfz hboundary
  filter_upwards [hC.2.mem_nhds ha,eventually_uniform_variation a (isCompact_closedBall z r)
    (fun w hw => by simpa using hunitr hw) hδ] with b hbC hb
  have hdiff := RootSeries.integerDigitFunction_differentiableOn (digits h b) (digits_bound h b)
  have hg : DiffContOnCl ℂ (F h b) (ball z r) := by
    refine ⟨hdiff.mono (ball_subset_closedBall.trans hunitr),?_⟩
    rw [closure_ball z hr.ne']
    exact hdiff.continuousOn.mono hunitr
  obtain ⟨w,hw,hfw⟩ := hstable (F h b) hg hb
  exact ⟨hbC,w,hball (ball_subset_ball hrε.le hw),hfw⟩

/-- If the central address has just one root in an isolated compact region,
then the union of all roots there over its coefficient cylinder is connected.
Root multiplicity is unrestricted. -/
theorem cylinder_rootUnion_connected {h : ℕ} (N : ℕ) (a : Address h)
    {K : Set ℂ} (hK : IsCompact K) (hunit : ∀z∈K,‖z‖<1)
    (hinside : ∀b∈cylinder N a,∀z∈K,F h b z=0 → z∈interior K)
    {z₀ : ℂ} (hz₀ : z₀∈K) (hf₀ : F h a z₀=0)
    (hunique : ∀z∈K,F h a z=0 → z=z₀) :
    IsConnected (rootUnion (cylinder N a) K) := by
  have hCc := CylinderPrefix.cylinder_isClosed N a
  have hCo := CylinderPrefix.cylinder_isOpen N a
  have haa : a∈cylinder N a := fun _ _ => rfl
  let S := rootUnion (cylinder N a) K
  have hS : IsCompact S := rootUnion_isCompact hCc.isCompact hK hunit
  have h₀S : z₀∈S := ⟨hz₀,a,haa,hf₀⟩
  have hside (U V : Set ℂ) (hU : IsClosed U) (hV : IsClosed V)
      (hcover : S⊆U∪V) (hdisj : Disjoint U V) (h₀U : z₀∈U) : S⊆U := by
    intro z hz
    by_contra hzU
    have hzV : z∈V := (hcover hz).resolve_left hzU
    let A := S∩V
    have hA : IsCompact A := hS.inter_right hV
    have hAO : A⊆interior K∩Uᶜ := by
      rintro w ⟨⟨hw,b,hb,hfb⟩,hwV⟩
      exact ⟨hinside b hb w hw hfb,fun hwU => Set.disjoint_left.mp hdisj hwU hwV⟩
    obtain ⟨δ,hδ,hLsub⟩ := hA.exists_cthickening_subset_open
      (isOpen_interior.inter hU.isOpen_compl) hAO
    let L := cthickening δ A
    have hL : IsCompact L := hA.cthickening
    have hLK : L⊆K := fun _ hw => interior_subset (hLsub hw).1
    have hLunit : ∀w∈L,‖w‖<1 := fun w hw => hunit w (hLK hw)
    have hLinside : ∀b∈cylinder N a,∀w∈L,F h b w=0 → w∈interior L := by
      intro b hb w hw hfw
      have hwS : w∈S := ⟨hLK hw,b,hb,hfw⟩
      have hwV : w∈V := (hcover hwS).resolve_left (hLsub hw).2
      exact thickening_subset_interior_cthickening δ A
        (self_subset_thickening hδ A ⟨hwS,hwV⟩)
    have hcl := restricted_root_predicate_isClopen ⟨hCc,hCo⟩ hL hLunit hLinside
    obtain ⟨b,hb,hfb⟩ := hz.2
    have hzL : z∈L := self_subset_cthickening A ⟨hz,hzV⟩
    obtain ⟨w,hw,hfw⟩ := (CylinderPrefix.root_predicate_on_cylinder hLunit N a hcl b hb).mp
      ⟨z,hzL,hfb⟩
    have hw₀ := hunique w (hLK hw) hfw
    exact (hLsub hw).2 (hw₀ ▸ h₀U)
  refine ⟨⟨z₀,h₀S⟩,?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hS.isClosed).mpr
  intro U V hU hV hcover hdisj
  rcases hcover h₀S with h₀U | h₀V
  · exact Or.inl (hside U V hU hV hcover hdisj h₀U)
  · exact Or.inr (hside V U hV hU (by simpa only [union_comm] using hcover) hdisj.symm h₀V)

end ArithmeticTopology.CylinderRootUnion
#print axioms ArithmeticTopology.CylinderRootUnion.rootUnion_isCompact
#print axioms ArithmeticTopology.CylinderRootUnion.restricted_root_predicate_isClopen
#print axioms ArithmeticTopology.CylinderRootUnion.cylinder_rootUnion_connected
