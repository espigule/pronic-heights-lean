import Pronic.Statements
import ArithmeticTopology.Classification
import ArithmeticTopology.FullRootLocalConnectedness

/-!
# The Peano structure of the core

For every `h ≥ 1` the core `𝒞_h` is a Peano compactum: its components are locally connected, and for every
`ε > 0` only finitely many of them have diameter at least `ε`. The core is not locally connected at a point
`x` if and only if infinitely many components meet every neighbourhood of `x`, and every such `x` is real
(`proposition_2_5`, Proposition 2.5 of the paper).

The proof has two parts.

* The core is locally connected at its nonreal points and at the points that are interior to `𝒞_h ∩ ℝ` in
  `ℝ`, because there it coincides with the root closure `𝒵_h`, which is locally connected. So every point `x`
  at which it fails to be locally connected lies in arbitrarily small open disks `U` such that the core is
  locally connected at all its points on the circle `∂U` (`Enclosed`).
* Let `K` be a compact set and let `U` be such a disk. Finitely many small connected subsets of `K` cover
  `K ∩ ∂U`. Hence only finitely many components of `K` meet `∂U`, and, for an open set `W` that contains the
  closure of `U`, only finitely many components of `K ∩ W` meet `∂U`. A component of `K ∩ W` that lies in `U`
  is a component of `K` (`component_eq_of_subset`).
-/

open Filter Topology Set Metric

namespace Pronic

open Spec (LocallyConnectedAt IsComponent ComponentsAccumulateAt PeanoCompactum)

variable {K S T U W : Set ℂ} {x y : ℂ}

/-! ### Local connectedness at a point -/

theorem locallyConnectedAt_of_space (h : LocallyConnectedSpace S) (hx : x ∈ S) :
    LocallyConnectedAt S x := by
  intro U hU
  obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.1 h ⟨x, hx⟩
    (Subtype.val ⁻¹' U) (continuous_induced_dom.continuousAt.preimage_mem_nhds hU)
  refine ⟨Subtype.val '' V, ?_, ⟨⟨x, ⟨x, hx⟩, mem_of_mem_nhds hV, rfl⟩,
    hVc.image _ continuous_induced_dom.continuousOn⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨hVU hy, y.2⟩
  · have h1 := preimage_coe_mem_nhds_subtype (s := S) (t := Subtype.val '' V) (a := ⟨x, hx⟩)
    refine h1.1 (mem_of_superset hV fun y hy => ⟨y, hy, rfl⟩)

theorem space_of_locallyConnectedAt (h : ∀ x ∈ S, LocallyConnectedAt S x) : LocallyConnectedSpace S := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨x, hx⟩ U hU
  obtain ⟨W, hW, hWU⟩ := (mem_nhds_subtype S ⟨x, hx⟩ U).1 hU
  obtain ⟨V, hVU, hVc, hVn⟩ := h x hx W hW
  refine ⟨Subtype.val ⁻¹' V, preimage_coe_mem_nhds_subtype.2 hVn, ?_, fun y hy => hWU (hVU hy).1⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_right.2 fun y hy => (hVU hy).2]
  exact hVc.isPreconnected

/-- Local connectedness at `x` depends only on the set near `x`. -/
theorem Spec.LocallyConnectedAt.congr (h : LocallyConnectedAt S x) {B : Set ℂ} (hB : B ∈ 𝓝 x)
    (hST : S ∩ B = T ∩ B) : LocallyConnectedAt T x := by
  intro U hU
  obtain ⟨V, hVU, hVc, hVn⟩ := h (U ∩ B) (inter_mem hU hB)
  refine ⟨V, fun y hy => ?_, hVc, ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hVU hy
    have h4 : y ∈ T ∩ B := by rw [← hST]; exact ⟨h3, h2⟩
    exact ⟨h1, h4.1⟩
  · rw [← nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds hB), ← hST]
    exact nhdsWithin_mono _ inter_subset_left hVn

/-- A connected subset of `K` that contains a point of a component lies in it. -/
theorem Spec.IsComponent.subset {C V : Set ℂ} (hC : IsComponent K C) (hV : IsPreconnected V) (hVK : V ⊆ K)
    (hne : (V ∩ C).Nonempty) : V ⊆ C := by
  obtain ⟨z, -, rfl⟩ := hC
  obtain ⟨y, h1, h2⟩ := hne
  rw [connectedComponentIn_eq h2]
  exact hV.subset_connectedComponentIn h1 hVK

theorem Spec.IsComponent.eq_of_mem {C : Set ℂ} (hC : IsComponent K C) (hy : y ∈ C) :
    C = connectedComponentIn K y := by
  obtain ⟨z, -, rfl⟩ := hC
  exact connectedComponentIn_eq hy

theorem Spec.IsComponent.subset_self {C : Set ℂ} (hC : IsComponent K C) : C ⊆ K := by
  obtain ⟨z, -, rfl⟩ := hC
  exact connectedComponentIn_subset _ _

theorem Spec.IsComponent.nonempty {C : Set ℂ} (hC : IsComponent K C) : C.Nonempty := by
  obtain ⟨z, hz, rfl⟩ := hC
  exact ⟨z, mem_connectedComponentIn hz⟩

theorem Spec.IsComponent.isPreconnected {C : Set ℂ} (hC : IsComponent K C) : IsPreconnected C := by
  obtain ⟨z, -, rfl⟩ := hC
  exact isPreconnected_connectedComponentIn

theorem Spec.IsComponent.isClosed {C : Set ℂ} (hK : IsClosed K) (hC : IsComponent K C) : IsClosed C := by
  refine isClosed_of_closure_subset ?_
  exact hC.subset hC.isPreconnected.closure (hK.closure_subset_iff.2 hC.subset_self)
    (hC.nonempty.mono fun y hy => ⟨subset_closure hy, hy⟩)

/-- A component inherits local connectedness from the whole set. -/
theorem Spec.LocallyConnectedAt.component {C : Set ℂ} (hC : IsComponent K C) (hx : x ∈ C)
    (h : LocallyConnectedAt K x) : LocallyConnectedAt C x := by
  intro U hU
  obtain ⟨V, h1, h2, h3⟩ := h U hU
  have hxV : x ∈ V := mem_of_mem_nhdsWithin (hC.subset_self hx) h3
  have hVC : V ⊆ C := hC.subset h2.isPreconnected (fun y hy => (h1 hy).2) ⟨x, hxV, hx⟩
  exact ⟨V, fun y hy => ⟨(h1 hy).1, hVC hy⟩, h2, nhdsWithin_mono _ hC.subset_self h3⟩

/-! ### Compact sets -/

/-- Finitely many small connected subsets of `K` cover a compact set of points at which `K` is locally
connected. -/
theorem exists_finite_cover {F : Set ℂ} (hF : IsCompact F) (hFK : F ⊆ K) (hW : IsOpen W) (hFW : F ⊆ W)
    (h : ∀ y ∈ F, LocallyConnectedAt K y) :
    ∃ 𝒱 : Set (Set ℂ), 𝒱.Finite ∧ (∀ V ∈ 𝒱, V ⊆ W ∩ K ∧ IsConnected V) ∧ F ⊆ ⋃₀ 𝒱 := by
  refine hF.induction_on (p := fun s => ∃ 𝒱 : Set (Set ℂ), 𝒱.Finite ∧
    (∀ V ∈ 𝒱, V ⊆ W ∩ K ∧ IsConnected V) ∧ s ⊆ ⋃₀ 𝒱) ?_ ?_ ?_ ?_
  · exact ⟨∅, finite_empty, fun V hV => hV.elim, empty_subset _⟩
  · rintro s t hst ⟨𝒱, h1, h2, h3⟩
    exact ⟨𝒱, h1, h2, hst.trans h3⟩
  · rintro s t ⟨𝒱, h1, h2, h3⟩ ⟨𝒱', h1', h2', h3'⟩
    refine ⟨𝒱 ∪ 𝒱', h1.union h1', fun V hV => hV.elim (h2 V) (h2' V), ?_⟩
    rw [sUnion_union]
    exact union_subset_union h3 h3'
  · intro y hy
    obtain ⟨V, hV1, hV2, hV3⟩ := h y hy W (hW.mem_nhds (hFW hy))
    refine ⟨V, nhdsWithin_mono _ hFK hV3, {V}, finite_singleton _, ?_, by rw [sUnion_singleton]⟩
    rintro _ rfl
    exact ⟨hV1, hV2⟩

/-- Let `U` be open and let `W` contain its closure. A component of `K ∩ W` that lies in `U` is a component
of the compact set `K`. -/
theorem component_eq_of_subset (hK : IsCompact K) (hU : IsOpen U) (hUW : closure U ⊆ W)
    (hy : y ∈ K ∩ W) (hsub : connectedComponentIn (K ∩ W) y ⊆ U) :
    connectedComponentIn K y = connectedComponentIn (K ∩ W) y := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono y inter_subset_left)
  have hyU : y ∈ U := hsub (mem_connectedComponentIn hy)
  have hLc : IsCompact (K ∩ closure U) := hK.inter_right isClosed_closure
  have hyL : y ∈ K ∩ closure U := ⟨hy.1, subset_closure hyU⟩
  have : CompactSpace (K ∩ closure U : Set ℂ) := isCompact_iff_compactSpace.1 hLc
  -- a relatively clopen part of `K ∩ closure U` that contains `y` and lies in `U`
  obtain ⟨P, hP, hyP, hPU⟩ : ∃ P : Set (K ∩ closure U : Set ℂ), IsClopen P ∧ ⟨y, hyL⟩ ∈ P ∧
      P ⊆ Subtype.val ⁻¹' U := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hcl : IsClosed (Subtype.val ⁻¹' U : Set (K ∩ closure U : Set ℂ))ᶜ :=
      (hU.preimage continuous_induced_dom).isClosed_compl
    obtain ⟨z, hz1, hz2⟩ := hcl.isCompact.inter_iInter_nonempty
      (fun s : {s : Set (K ∩ closure U : Set ℂ) // IsClopen s ∧ ⟨y, hyL⟩ ∈ s} => (s : Set _))
      (fun s => s.2.1.1) fun u => by
        have h1 : IsClopen (⋂ i ∈ u, (i : Set (K ∩ closure U : Set ℂ))) :=
          isClopen_biInter_finset fun i _ => i.2.1
        obtain ⟨z, hz, hzU⟩ := not_subset.1 (hcon _ h1 (mem_iInter₂.2 fun i _ => i.2.2))
        exact ⟨z, hzU, hz⟩
    rw [← connectedComponent_eq_iInter_isClopen] at hz2
    apply hz1
    refine hsub (connectedComponentIn_mono y (inter_subset_inter_right K hUW) ?_)
    rw [connectedComponentIn_eq_image hyL]
    exact ⟨z, hz2, rfl⟩
  -- it is relatively clopen in `K`
  obtain ⟨O, hO, hOP⟩ := isOpen_induced_iff.1 hP.2
  have hPe : (Subtype.val '' P : Set ℂ) = K ∩ (U ∩ O) := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2.1, hPU hz, by rw [← hOP] at hz; exact hz⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨z, h1, subset_closure h2⟩, by rw [← hOP]; exact h3, rfl⟩
  have h1 : IsClosed (Subtype.val '' P : Set ℂ) := (hP.1.isCompact.image continuous_induced_dom).isClosed
  have h2 : IsClosed (K ∩ (U ∩ O)ᶜ) := hK.isClosed.inter (hU.inter hO).isClosed_compl
  have h3 : connectedComponentIn K y ⊆ Subtype.val '' P := by
    have hcov : connectedComponentIn K y ⊆ Subtype.val '' P ∪ K ∩ (U ∩ O)ᶜ := by
      intro z hz
      have hzK := connectedComponentIn_subset _ _ hz
      by_cases h : z ∈ U ∩ O
      · exact Or.inl (by rw [hPe]; exact ⟨hzK, h⟩)
      · exact Or.inr ⟨hzK, h⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _ h1 h2
      hcov (by
        rw [hPe]
        exact eq_empty_of_subset_empty fun z hz => hz.2.2.2 hz.2.1.2) with h | h
    · exact h
    · exact absurd (hPe ▸ mem_image_of_mem _ hyP : y ∈ K ∩ (U ∩ O)).2 (h (mem_connectedComponentIn hy.1)).2
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy.1)
    fun z hz => ⟨connectedComponentIn_subset _ _ hz, ?_⟩
  obtain ⟨w, hw, rfl⟩ := h3 hz
  exact hUW (subset_closure (hPU hw))

/-- A connected set that meets the open set `U` and not its boundary lies in `U`. -/
theorem subset_of_frontier {C : Set ℂ} (hC : IsPreconnected C) (hU : IsOpen U) (h1 : (C ∩ U).Nonempty)
    (h2 : ¬ (C ∩ frontier U).Nonempty) : C ⊆ U := by
  refine hC.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) h1
  by_cases h : z ∈ closure U
  · refine Or.inl ?_
    by_contra h3
    refine h2 ⟨z, hz, ?_⟩
    rw [hU.frontier_eq]
    exact ⟨h, h3⟩
  · exact Or.inr h

/-- The components of `K` that contain one of finitely many nonempty sets are finite in number. -/
theorem finite_components {𝒱 : Set (Set ℂ)} (h𝒱 : 𝒱.Finite) (hne : ∀ V ∈ 𝒱, V.Nonempty) (K : Set ℂ) :
    {C | IsComponent K C ∧ ∃ V ∈ 𝒱, V ⊆ C}.Finite := by
  refine (h𝒱.biUnion (t := fun V => {C | IsComponent K C ∧ V ⊆ C ∧ V ∈ 𝒱}) fun V hV => ?_).subset ?_
  · refine Set.Subsingleton.finite ?_
    rintro C ⟨h1, h2, -⟩ C' ⟨h1', h2', -⟩
    obtain ⟨v, hv⟩ := hne V hV
    rw [h1.eq_of_mem (h2 hv), h1'.eq_of_mem (h2' hv)]
  · rintro C ⟨h1, V, hV, h2⟩
    exact mem_iUnion₂.2 ⟨V, hV, h1, h2, hV⟩

/-- Let `K` be compact and locally connected at its points on the boundary of the open set `U ∋ x`. If only
finitely many components of `K` meet `U`, then `x` has a connected neighbourhood in `K` that lies in any given
open set `W` containing the closure of `U`. -/
theorem exists_connected_nhds (hK : IsCompact K) (hU : IsOpen U) (hW : IsOpen W) (hUW : closure U ⊆ W)
    (hF : ∀ y ∈ K ∩ frontier U, LocallyConnectedAt K y) (hxK : x ∈ K) (hxU : x ∈ U)
    (hfin : {C | IsComponent K C ∧ (C ∩ U).Nonempty}.Finite) :
    ∃ V, V ⊆ W ∩ K ∧ IsConnected V ∧ V ∈ 𝓝[K] x := by
  have hUW' : U ⊆ W := subset_closure.trans hUW
  obtain ⟨𝒱, h1, h2, h3⟩ := exists_finite_cover (hK.inter_right isClosed_frontier) inter_subset_left hW
    (fun y hy => hUW (frontier_subset_closure hy.2)) hF
  -- finitely many components of `K ∩ W` meet `U`
  have hcomp : {C | IsComponent (K ∩ W) C ∧ (C ∩ U).Nonempty}.Finite := by
    refine ((finite_components h1 (fun V hV => (h2 V hV).2.nonempty) (K ∩ W)).union hfin).subset ?_
    rintro C ⟨hC, y, hyC, hyU⟩
    by_cases h : (C ∩ frontier U).Nonempty
    · obtain ⟨z, hz, hzF⟩ := h
      obtain ⟨V, hV, hzV⟩ := h3 ⟨(hC.subset_self hz).1, hzF⟩
      exact Or.inl ⟨hC, V, hV, hC.subset (h2 V hV).2.isPreconnected
        (fun w hw => ((h2 V hV).1 hw).symm) ⟨z, hzV, hz⟩⟩
    · have hyE := hC.subset_self hyC
      have hCU := subset_of_frontier hC.isPreconnected hU ⟨y, hyC, hyU⟩ h
      have e := hC.eq_of_mem hyC
      rw [e] at hCU
      refine Or.inr ⟨⟨y, hyE.1, ?_⟩, y, hyC, hyU⟩
      rw [component_eq_of_subset hK hU hUW hyE hCU]
      exact e
  have hxE : x ∈ K ∩ W := ⟨hxK, hUW' hxU⟩
  refine ⟨connectedComponentIn (K ∩ W) x, fun y hy => (connectedComponentIn_subset _ _ hy).symm,
    isConnected_connectedComponentIn_iff.2 hxE, ?_⟩
  -- the other ones stay away from `x`
  have hO : (⋂ C ∈ {C | (IsComponent (K ∩ W) C ∧ (C ∩ U).Nonempty) ∧ x ∉ C}, (closure C)ᶜ) ∈ 𝓝 x := by
    have hfin' : {C | (IsComponent (K ∩ W) C ∧ (C ∩ U).Nonempty) ∧ x ∉ C}.Finite :=
      hcomp.subset fun C hC => hC.1
    refine (biInter_mem hfin').2 ?_
    rintro C ⟨⟨hC, -⟩, hxC⟩
    refine isClosed_closure.isOpen_compl.mem_nhds fun hx => hxC ?_
    have h4 : IsPreconnected (insert x C) := hC.isPreconnected.subset_closure (subset_insert x C)
      (insert_subset hx subset_closure)
    refine hC.subset h4 (insert_subset hxE hC.subset_self) ?_ (mem_insert x C)
    exact hC.nonempty.mono fun y hy => ⟨mem_insert_of_mem x hy, hy⟩
  refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (inter_mem hO (hU.mem_nhds hxU)))
    self_mem_nhdsWithin) ?_
  rintro y ⟨⟨hyO, hyU⟩, hyK⟩
  have hyE : y ∈ K ∩ W := ⟨hyK, hUW' hyU⟩
  have hyC := mem_connectedComponentIn hyE
  have h5 : x ∈ connectedComponentIn (K ∩ W) y := by
    by_contra h
    exact mem_iInter₂.1 hyO _ ⟨⟨⟨y, hyE, rfl⟩, y, hyC, hyU⟩, h⟩ (subset_closure hyC)
  rwa [← connectedComponentIn_eq h5]

/-! ### Compact sets with enclosed exceptional points -/

/-- Every point at which `K` is not locally connected lies in arbitrarily small open sets `U` such that `K`
is locally connected at all its points on the boundary of `U`. -/
def Enclosed (K : Set ℂ) : Prop := ∀ x ∈ K, ¬ LocallyConnectedAt K x → ∀ r > 0, ∃ U, IsOpen U ∧ x ∈ U ∧
  closure U ⊆ ball x r ∧ ∀ y ∈ K ∩ frontier U, LocallyConnectedAt K y

theorem Enclosed.component {C : Set ℂ} (hE : Enclosed K) (hC : IsComponent K C) : Enclosed C := by
  intro x hx h r hr
  obtain ⟨U, h1, h2, h3, h4⟩ := hE x (hC.subset_self hx) (fun h' => h (h'.component hC hx)) r hr
  exact ⟨U, h1, h2, h3, fun y hy => (h4 y ⟨hC.subset_self hy.1, hy.2⟩).component hC hy.1⟩

theorem Enclosed.accumulate (hE : Enclosed K) (hK : IsCompact K) (hx : x ∈ K)
    (h : ¬ LocallyConnectedAt K x) : ComponentsAccumulateAt K x := by
  intro O hO hfin
  refine h fun U₀ hU₀ => ?_
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem hU₀ hO)
  obtain ⟨U, hU, hxU, hUr, hF⟩ := hE x hx h r hr
  obtain ⟨V, h1, h2, h3⟩ := exists_connected_nhds hK hU isOpen_ball hUr hF hx hxU
    (hfin.subset fun C hC => ⟨hC.1, hC.2.mono (inter_subset_inter_right C fun y hy =>
      (hrs (hUr (subset_closure hy))).2)⟩)
  exact ⟨V, fun y (hy : y ∈ V) => ⟨(hrs (h1 hy).1).1, (h1 hy).2⟩, h2, h3⟩

/-- At a point that is a limit of infinitely many components, a set is not locally connected. -/
theorem not_locallyConnectedAt_of_accumulate (hx : x ∈ K) (h : ComponentsAccumulateAt K x) :
    ¬ LocallyConnectedAt K x := by
  intro hl
  obtain ⟨V, h1, h2, h3⟩ := hl univ univ_mem
  obtain ⟨O, hO, hOV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h3
  refine h O hO ((finite_singleton (connectedComponentIn K x)).subset ?_)
  rintro C ⟨hC, y, hyC, hyO⟩
  have hyV : y ∈ V := hOV ⟨hyO, hC.subset_self hyC⟩
  have hVC : V ⊆ C := hC.subset h2.isPreconnected (fun z hz => (h1 hz).2) ⟨y, hyV, hyC⟩
  exact hC.eq_of_mem (hVC (mem_of_mem_nhdsWithin hx h3))

theorem Enclosed.peanoCompactum (hE : Enclosed K) (hK : IsCompact K) : PeanoCompactum K := by
  refine ⟨hK, fun C hC => space_of_locallyConnectedAt fun x hx => ?_, fun ε hε => ?_⟩
  · -- a component has only one component
    by_contra h
    refine (hE.component hC).accumulate (hK.of_isClosed_subset (hC.isClosed hK.isClosed) hC.subset_self) hx h
      univ univ_mem ((finite_singleton C).subset ?_)
    rintro D ⟨hD, -⟩
    exact Subset.antisymm hD.subset_self (hD.subset hC.isPreconnected Subset.rfl
      (hD.nonempty.mono fun y hy => ⟨hD.subset_self hy, hy⟩))
  · -- large components
    have key : {C | IsComponent K C ∧ ε ≤ Metric.diam C ∧ (C ∩ K).Nonempty}.Finite := by
      refine hK.induction_on
        (p := fun s => {C | IsComponent K C ∧ ε ≤ Metric.diam C ∧ (C ∩ s).Nonempty}.Finite) ?_ ?_ ?_ ?_
      · refine finite_empty.subset ?_
        rintro C ⟨-, -, y, -, hy⟩
        exact hy
      · intro s t hst h
        exact h.subset fun C hC => ⟨hC.1, hC.2.1, hC.2.2.mono (inter_subset_inter_right _ hst)⟩
      · intro s t hs ht
        refine (hs.union ht).subset ?_
        rintro C ⟨h1, h2, y, hy, h | h⟩
        · exact Or.inl ⟨h1, h2, y, hy, h⟩
        · exact Or.inr ⟨h1, h2, y, hy, h⟩
      · intro x hx
        by_cases h : LocallyConnectedAt K x
        · obtain ⟨V, h1, h2, h3⟩ := h univ univ_mem
          refine ⟨V, h3, (finite_components (finite_singleton V) (fun V' hV' => ?_) K).subset ?_⟩
          · rw [mem_singleton_iff.1 hV']; exact h2.nonempty
          · rintro C ⟨hC, -, y, hy, hyV⟩
            exact ⟨hC, V, rfl, hC.subset h2.isPreconnected (fun z hz => (h1 hz).2) ⟨y, hyV, hy⟩⟩
        · obtain ⟨U, hU, hxU, hUr, hF⟩ := hE x hx h (ε / 3) (by linarith)
          obtain ⟨𝒱, h1, h2, h3⟩ := exists_finite_cover (hK.inter_right isClosed_frontier)
            inter_subset_left isOpen_univ (subset_univ _) hF
          refine ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU),
            (finite_components h1 (fun V hV => (h2 V hV).2.nonempty) K).subset ?_⟩
          rintro C ⟨hC, hCε, hCU⟩
          have h4 : (C ∩ frontier U).Nonempty := by
            by_contra h4
            have h5 := (subset_of_frontier hC.isPreconnected hU hCU h4).trans (subset_closure.trans hUr)
            have h6 := (Metric.diam_mono h5 isBounded_ball).trans (Metric.diam_ball (by linarith))
            linarith
          obtain ⟨z, hz, hzF⟩ := h4
          obtain ⟨V, hV, hzV⟩ := h3 ⟨hC.subset_self hz, hzF⟩
          exact ⟨hC, V, hV, hC.subset (h2 V hV).2.isPreconnected (fun w hw => ((h2 V hV).1 hw).2)
            ⟨z, hzV, hz⟩⟩
    refine key.subset ?_
    rintro C ⟨hC, hCε⟩
    exact ⟨hC, hCε, hC.nonempty.mono fun y hy => ⟨hy, hC.subset_self hy⟩⟩

/-! ### The core -/

theorem isCompact_C (h : ℕ) : IsCompact (Spec.C h) := by
  refine (isCompact_closedBall (0 : ℂ) ((h : ℝ) + 1)).of_isClosed_subset isClosed_closure fun z hz => ?_
  rw [mem_closedBall, dist_zero_right]
  have := (ArithmeticTopology.Classification.core_norm_bounds (h := (h : ℤ)) (Int.natCast_nonneg h) hz).2
  simpa using this

variable {h : ℕ}

theorem mem_C_of_nonreal (hx : x ∈ Spec.Z h) (hi : x.im ≠ 0) : x ∈ Spec.C h :=
  ArithmeticTopology.GeometricInputs.nonreal_rootClosure_mem_core hx hi

theorem C_subset_Z : Spec.C h ⊆ Spec.Z h := closure_mono fun _ hz => hz.1

theorem locallyConnectedAt_Z (hh : 1 ≤ h) (hx : x ∈ Spec.Z h) : LocallyConnectedAt (Spec.Z h) x :=
  locallyConnectedAt_of_space (ArithmeticTopology.FullRootLocalConnectedness.rootClosure_locallyConnected hh) hx

/-- The core is locally connected at its nonreal points. -/
theorem locallyConnectedAt_C_of_nonreal (hh : 1 ≤ h) (hx : x ∈ Spec.C h) (hi : x.im ≠ 0) :
    LocallyConnectedAt (Spec.C h) x := by
  refine (locallyConnectedAt_Z hh (C_subset_Z hx)).congr (B := {z | z.im ≠ 0})
    ((isOpen_ne.preimage Complex.continuous_im).mem_nhds hi) ?_
  exact Subset.antisymm (fun z hz => ⟨mem_C_of_nonreal hz.1 hz.2, hz.2⟩) fun z hz => ⟨C_subset_Z hz.1, hz.2⟩

/-- The core is locally connected at the points that are interior to its real slice. -/
theorem locallyConnectedAt_C_of_interior (hh : 1 ≤ h) {t : ℝ}
    (ht : t ∈ interior {s : ℝ | (s : ℂ) ∈ Spec.C h}) : LocallyConnectedAt (Spec.C h) t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
  have hsub : interior {s : ℝ | (s : ℂ) ∈ Spec.C h} ⊆ {s : ℝ | (s : ℂ) ∈ Spec.C h} := interior_subset
  have htC : (t : ℂ) ∈ Spec.C h := hsub ht
  refine (locallyConnectedAt_Z hh (C_subset_Z htC)).congr (ball_mem_nhds _ hδ) ?_
  refine Subset.antisymm (fun z hz => ⟨?_, hz.2⟩) fun z hz => ⟨C_subset_Z hz.1, hz.2⟩
  by_cases hi : z.im = 0
  · have hzr : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have h1 : z.re ∈ ball t δ := by
      have := hz.2
      rwa [← hzr, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm] at this
    rw [← hzr]
    exact hsub (hball h1)
  · exact mem_C_of_nonreal hz.1 hi

/-- The points at which the core is not locally connected are enclosed by small circles that avoid them. -/
theorem enclosed_C (hh : 1 ≤ h) : Enclosed (Spec.C h) := by
  intro x hx hl r hr
  have hi : x.im = 0 := by
    by_contra hi
    exact hl (locallyConnectedAt_C_of_nonreal hh hx hi)
  obtain ⟨t, rfl⟩ : ∃ t : ℝ, x = t := ⟨x.re, by apply Complex.ext <;> simp [hi]⟩
  -- arbitrarily close to `t`, on both sides, there are real points that are not exceptional
  have key : ∀ a b : ℝ, a < b → ∃ s ∈ Ioo a b, (s : ℂ) ∈ Spec.C h → LocallyConnectedAt (Spec.C h) s := by
    intro a b hab
    by_contra hcon
    simp only [not_exists, not_and, Classical.not_imp] at hcon
    obtain ⟨s, hs⟩ := nonempty_Ioo.2 hab
    exact (hcon s hs).2 (locallyConnectedAt_C_of_interior hh
      (mem_interior.2 ⟨Ioo a b, fun s hs => (hcon s hs).1, isOpen_Ioo, hs⟩))
  obtain ⟨a, ha, haC⟩ := key (t - r) t (by linarith)
  obtain ⟨b, hb, hbC⟩ := key t (t + r) (by linarith)
  have hρ : (b - a) / 2 ≠ 0 := by have := ha.2; have := hb.1; linarith
  have hreal : ∀ s c : ℝ, dist (s : ℂ) (c : ℂ) = |s - c| := fun s c => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2), isOpen_ball, ?_, ?_, ?_⟩
  · rw [mem_ball, hreal, abs_lt]
    constructor <;> linarith [ha.2, hb.1]
  · refine closure_ball_subset_closedBall.trans fun z hz => ?_
    rw [mem_closedBall] at hz
    rw [mem_ball]
    have h1 := dist_triangle z (((a + b) / 2 : ℝ) : ℂ) (t : ℂ)
    rw [hreal] at h1
    have h2 : |(a + b) / 2 - t| < r - (b - a) / 2 := by
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    linarith
  · rintro z ⟨hz, hzF⟩
    rw [frontier_ball _ hρ, mem_sphere] at hzF
    by_cases hzi : z.im = 0
    · obtain ⟨s, rfl⟩ : ∃ s : ℝ, z = s := ⟨z.re, by apply Complex.ext <;> simp [hzi]⟩
      rw [hreal] at hzF
      rcases abs_choice (s - (a + b) / 2) with h | h
      · have : s = b := by rw [h] at hzF; linarith
        rw [this] at hz ⊢
        exact hbC hz
      · have : s = a := by rw [h] at hzF; linarith
        rw [this] at hz ⊢
        exact haC hz
    · exact locallyConnectedAt_C_of_nonreal hh hz hzi

/-- **Proposition 2.5** (Peano structure of the core). -/
theorem proposition_2_5 : Spec.PeanoStructure := by
  intro h hh
  have hE := enclosed_C hh
  have hK := isCompact_C h
  refine ⟨hE.peanoCompactum hK, fun x hx => ⟨⟨hE.accumulate hK hx,
    not_locallyConnectedAt_of_accumulate hx⟩, fun hl => ?_⟩⟩
  by_contra hi
  exact hl (locallyConnectedAt_C_of_nonreal hh hx hi)

end Pronic
