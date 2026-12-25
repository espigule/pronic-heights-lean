import ArithmeticTopology.InnerConnectedNeighborhoods
import ArithmeticTopology.WholePlaneGeometry

/-! Local connectedness of the actual compact disk root locus. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.ParameterLocalConnectedness

/-- Ambient connected relative neighborhoods give the usual subtype notion
of local connectedness. -/
theorem locallyConnected_of_connected_neighborhoods {S : Set ℂ}
    (H : ∀z∈S,∀ε:ℝ,0<ε → ∃V:Set ℂ,
      V∈𝓝[S] z ∧ IsConnected V ∧ V⊆S∩ball z ε) : LocallyConnectedSpace S := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro z U hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨V,hV,hVc,hVs⟩ := H z z.property ε hε
  refine ⟨Subtype.val ⁻¹' V,?_,?_,?_⟩
  · rw [←map_nhds_subtype_val z] at hV
    exact hV
  · apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' ((Subtype.val : S→ℂ) ⁻¹' V)=V := by
      ext w
      constructor
      · rintro ⟨v,hv,rfl⟩; exact hv
      · intro hw; exact ⟨⟨w,(hVs hw).1⟩,hw,rfl⟩
    rw [he]
    exact hVc.isPreconnected
  · intro w hw
    exact hball (show w∈ball z ε from (hVs hw).2)

/-- At a unit-circle point the root locus agrees locally with a closed disk,
so ordinary convex disk caps give connected relative neighborhoods. -/
theorem circle_connected_neighborhood {h : ℕ} (hh : 1≤h)
    {z : ℂ} (hz : ‖z‖=1) {ε : ℝ} (hε : 0<ε) :
    ∃V:Set ℂ,V∈𝓝[ParameterDisk.diskRoots h] z ∧ IsConnected V ∧
      V⊆ParameterDisk.diskRoots h∩ball z ε := by
  have hroot : rootClosure (h:ℤ)∈𝓝 z := by
    apply mem_interior_iff_mem_nhds.mp
    rw [GeometricInputs.interior_rootClosure_eq_interior_core]
    exact WholePlaneGeometry.unit_circle_mem_interior_core hh hz
  have hlo : ((h:ℝ)+1)⁻¹<‖z‖ := by
    rw [hz]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<h+1 by omega))
  have hlow : {w:ℂ | ((h:ℝ)+1)⁻¹<‖w‖}∈𝓝 z :=
    (isOpen_lt continuous_const continuous_norm).mem_nhds hlo
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hroot hlow)
  let t := min δ ε
  have ht : 0<t := lt_min hδ hε
  let V := ball z t∩closedBall (0:ℂ) 1
  have hzV : z∈V := ⟨mem_ball_self ht,by simp [hz]⟩
  have hVconn : IsConnected V :=
    ⟨⟨z,hzV⟩,((convex_ball z t).inter (convex_closedBall (0:ℂ) 1)).isPreconnected⟩
  have hVsub : V⊆ParameterDisk.diskRoots h∩ball z ε := by
    rintro w ⟨hw,hwunit⟩
    have hwδ := hδsub (ball_subset_ball (min_le_left _ _) hw)
    refine ⟨⟨hwδ.1,hwδ.2.le,?_⟩,ball_subset_ball (min_le_right _ _) hw⟩
    simpa using hwunit
  have hVnhds : V∈𝓝[ParameterDisk.diskRoots h] z := by
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨ball z t,ball_mem_nhds z ht,?_⟩
    rintro w ⟨hw,hwS⟩
    exact ⟨hw,by simpa using hwS.2.2⟩
  exact ⟨V,hVnhds,hVconn,hVsub⟩

/-- The actual compact full root-parameter locus in the closed unit disk
is locally connected at every positive coefficient height. -/
theorem diskRoots_locallyConnected {h : ℕ} (hh : 1≤h) :
    LocallyConnectedSpace (ParameterDisk.diskRoots h) := by
  apply locallyConnected_of_connected_neighborhoods
  intro z hz ε hε
  rcases lt_or_eq_of_le hz.2.2 with hlt | heq
  · exact InnerConnectedNeighborhoods.diskRoots_connected_neighborhood hh hz hlt hε
  · exact circle_connected_neighborhood hh heq hε

end ArithmeticTopology.ParameterLocalConnectedness
#print axioms ArithmeticTopology.ParameterLocalConnectedness.locallyConnected_of_connected_neighborhoods
#print axioms ArithmeticTopology.ParameterLocalConnectedness.circle_connected_neighborhood
#print axioms ArithmeticTopology.ParameterLocalConnectedness.diskRoots_locallyConnected
