import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd

/-! Local connectedness under quotient maps and compact continuous images. -/
noncomputable section
open Set Filter Topology
open scoped Topology
namespace ArithmeticTopology.QuotientLocalConnectedness

theorem of_quotient {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] {f : X→Y} (hf : IsQuotientMap f) : LocallyConnectedSpace Y := by
  apply locallyConnectedSpace_iff_connectedComponentIn_open.mpr
  intro U hU y _
  apply hf.isOpen_preimage.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hxU : x∈f ⁻¹' U := connectedComponentIn_subset U y hx
  have hN : connectedComponentIn (f ⁻¹' U) x∈𝓝 x :=
    connectedComponentIn_mem_nhds ((hU.preimage hf.continuous).mem_nhds hxU)
  apply Filter.mem_of_superset hN
  intro z hz
  have hI : f '' connectedComponentIn (f ⁻¹' U) x⊆connectedComponentIn U (f x) :=
    (isPreconnected_connectedComponentIn.image _ hf.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hxU))
      (by rintro w ⟨v,hv,rfl⟩; exact connectedComponentIn_subset (f ⁻¹' U) x hv)
  rw [connectedComponentIn_eq hx]
  exact hI (mem_image_of_mem _ hz)

theorem of_compact_surjective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] [LocallyConnectedSpace X]
    {f : X→Y} (hf : Continuous f) (hs : Function.Surjective f) : LocallyConnectedSpace Y :=
  of_quotient (IsQuotientMap.of_surjective_continuous hs hf)

theorem sum_locallyConnected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyConnectedSpace X] [LocallyConnectedSpace Y] : LocallyConnectedSpace (X⊕Y) := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro z U hU
  cases z with
  | inl x =>
    have hp : Sum.inl ⁻¹' U∈𝓝 x := continuous_inl.continuousAt.eventually hU
    obtain ⟨V,hV,hVc,hVs⟩ := locallyConnectedSpace_iff_connected_subsets.mp
      (inferInstance : LocallyConnectedSpace X) x _ hp
    refine ⟨Sum.inl '' V,?_,hVc.image _ continuous_inl.continuousOn,?_⟩
    · rw [←IsOpenEmbedding.inl.map_nhds_eq x]
      exact image_mem_map hV
    · rintro w ⟨v,hv,rfl⟩; exact hVs hv
  | inr y =>
    have hp : Sum.inr ⁻¹' U∈𝓝 y := continuous_inr.continuousAt.eventually hU
    obtain ⟨V,hV,hVc,hVs⟩ := locallyConnectedSpace_iff_connected_subsets.mp
      (inferInstance : LocallyConnectedSpace Y) y _ hp
    refine ⟨Sum.inr '' V,?_,hVc.image _ continuous_inr.continuousOn,?_⟩
    · rw [←IsOpenEmbedding.inr.map_nhds_eq y]
      exact image_mem_map hV
    · rintro w ⟨v,hv,rfl⟩; exact hVs hv

/-- A compact locally connected subset has a locally connected image under
any continuous map to a Hausdorff space. -/
theorem compact_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {S : Set X} (hS : IsCompact S) (hLC : LocallyConnectedSpace S)
    (f : X→Y) (hf : ContinuousOn f S) : LocallyConnectedSpace (f '' S) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : LocallyConnectedSpace S := hLC
  let g : S→f '' S := fun x => ⟨f x,mem_image_of_mem f x.property⟩
  have hg : Continuous g := (continuousOn_iff_continuous_restrict.mp hf).subtype_mk _
  apply of_compact_surjective hg
  rintro ⟨y,x,hx,rfl⟩
  exact ⟨⟨x,hx⟩,rfl⟩

/-- Finite compact gluing preserves local connectedness, without requiring
that the two sets or their intersection be connected. -/
theorem compact_union {X : Type*} [TopologicalSpace X] [T2Space X]
    {S T : Set X} (hS : IsCompact S) (hT : IsCompact T)
    (hLS : LocallyConnectedSpace S) (hLT : LocallyConnectedSpace T) :
    LocallyConnectedSpace ↥(S∪T) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  letI : CompactSpace T := isCompact_iff_compactSpace.mp hT
  letI : LocallyConnectedSpace S := hLS
  letI : LocallyConnectedSpace T := hLT
  letI : LocallyConnectedSpace (S⊕T) := sum_locallyConnected
  let g : (S⊕T)→↥(S∪T) := Sum.elim (fun x => ⟨x,Or.inl x.property⟩)
    (fun x => ⟨x,Or.inr x.property⟩)
  have hg : Continuous g :=
    (continuous_subtype_val.subtype_mk _).sumElim (continuous_subtype_val.subtype_mk _)
  apply of_compact_surjective hg
  rintro ⟨x,hx|hx⟩
  · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
  · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩

end ArithmeticTopology.QuotientLocalConnectedness
#print axioms ArithmeticTopology.QuotientLocalConnectedness.of_quotient
#print axioms ArithmeticTopology.QuotientLocalConnectedness.of_compact_surjective
#print axioms ArithmeticTopology.QuotientLocalConnectedness.sum_locallyConnected
#print axioms ArithmeticTopology.QuotientLocalConnectedness.compact_image
#print axioms ArithmeticTopology.QuotientLocalConnectedness.compact_union
