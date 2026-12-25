import ArithmeticTopology.ReciprocalComponentGeometry

noncomputable section
open Set
namespace ArithmeticTopology.ReciprocalCentralComponent
open Classification ReciprocalComponentGeometry

private theorem one_mem {h:ℤ} (hh:1≤h) : (1:ℂ)∈closedExteriorCore h :=
  ⟨GeometricInputs.unit_circle_subset_coreClosure hh (by simp),by simp⟩

theorem exterior_central_conj {h:ℤ} (hh:1≤h) {z:ℂ}
    (hz:z∈connectedComponentIn (closedExteriorCore h) (1:ℂ)) :
    (starRingEnd ℂ) z∈connectedComponentIn (closedExteriorCore h) (1:ℂ) := by
  have hc := (isPreconnected_connectedComponentIn (F:=closedExteriorCore h) (x:=(1:ℂ))).image (starRingEnd ℂ)
    Complex.continuous_conj.continuousOn
  have hs : (starRingEnd ℂ) '' connectedComponentIn (closedExteriorCore h) (1:ℂ) ⊆
      closedExteriorCore h := by
    rintro _ ⟨w,hw,rfl⟩
    have hm := connectedComponentIn_subset _ _ hw
    exact ⟨core_conj_mem hm.1,by simpa using hm.2⟩
  have h1 : (1:ℂ)∈(starRingEnd ℂ) '' connectedComponentIn (closedExteriorCore h) (1:ℂ) :=
    ⟨1,mem_connectedComponentIn (one_mem hh),by simp⟩
  exact hc.subset_connectedComponentIn h1 hs (mem_image_of_mem _ hz)

/-- Exactly the exterior and reciprocal central components meet across the unit circle. -/
theorem central_component_eq {h:ℤ} (hh:1≤h) :
    connectedComponentIn (coreClosure h) (1:ℂ) =
      connectedComponentIn (closedExteriorCore h) (1:ℂ) ∪
        (fun z:ℂ => z⁻¹) '' connectedComponentIn (closedExteriorCore h) (1:ℂ) := by
  let B:=connectedComponentIn (closedExteriorCore h) (1:ℂ)
  have hB : IsConnected B := isConnected_connectedComponentIn_iff.mpr (one_mem hh)
  have hsub : B⊆coreClosure h := fun _ hw=>(connectedComponentIn_subset _ _ hw).1
  have h1 : (1:ℂ)∈B := mem_connectedComponentIn (one_mem hh)
  have hi : ContinuousOn (fun z:ℂ => z⁻¹) B :=
    continuousOn_inv₀.mono (fun _ hw he=>zero_not_mem_core (by omega) (he ▸ hsub hw))
  have hunion : B∪(fun z:ℂ => z⁻¹) '' B ⊆ connectedComponentIn (coreClosure h) (1:ℂ) := by
    have hI : IsConnected ((fun z:ℂ => z⁻¹) '' B) := hB.image _ hi
    have hmeet : (B∩(fun z:ℂ => z⁻¹) '' B).Nonempty := ⟨1,h1,⟨1,h1,by simp⟩⟩
    apply (hB.union hmeet hI).isPreconnected.subset_connectedComponentIn
    · exact Or.inl h1
    · rintro z (hz|⟨w,hw,rfl⟩)
      · exact hsub hz
      · exact (coreClosure_inv_iff h w).mpr (hsub hw)
  apply Subset.antisymm ?_ hunion
  intro z hz
  have hf := fold_component_subset hh (one_mem hh) (mem_image_of_mem outwardFold hz)
  by_cases hn:1≤‖z‖
  · exact Or.inl (by simpa only [outwardFold,if_pos hn] using hf)
  · have hc : ((starRingEnd ℂ) z)⁻¹∈B := by simpa only [outwardFold,if_neg hn] using hf
    have hzi : z⁻¹∈B := by simpa using exterior_central_conj hh hc
    exact Or.inr ⟨z⁻¹,hzi,inv_inv z⟩

/-- The reciprocal copy of a noncentral exterior component is exactly one
whole-plane core component, and remains strictly inside the unit circle. -/
theorem inverse_noncentral_component {h:ℤ} (hh:1≤h) {z:ℂ} (hz:z∈closedExteriorCore h)
    (hc:connectedComponentIn (closedExteriorCore h) z ≠
      connectedComponentIn (closedExteriorCore h) (1:ℂ)) :
    connectedComponentIn (coreClosure h) z⁻¹ =
      (fun w:ℂ => w⁻¹) '' connectedComponentIn (closedExteriorCore h) z ∧
    ∀w∈connectedComponentIn (coreClosure h) z⁻¹,‖w‖<1 := by
  have he : connectedComponentIn (coreClosure h) z⁻¹ =
      (fun w:ℂ => w⁻¹) '' connectedComponentIn (closedExteriorCore h) z := by
    rw [←inverse_component (by omega) hz.1,noncentral_component_eq hh hz hc]
  refine ⟨he,?_⟩
  intro w hw
  rw [he] at hw
  obtain ⟨v,hv,rfl⟩:=hw
  have hn : 1<‖v‖ := noncentral_norm_gt_one hh hz hc
    ((noncentral_component_eq hh hz hc).symm ▸ hv)
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hn
end ArithmeticTopology.ReciprocalCentralComponent
#print axioms ArithmeticTopology.ReciprocalCentralComponent.exterior_central_conj
#print axioms ArithmeticTopology.ReciprocalCentralComponent.central_component_eq
#print axioms ArithmeticTopology.ReciprocalCentralComponent.inverse_noncentral_component
