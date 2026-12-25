import ArithmeticTopology.ReciprocalComponentGeometry

/-! Reciprocal gluing for arbitrary conjugation-invariant sets. No arithmetic
hypothesis, closedness, boundedness or local connectedness is assumed here. -/
noncomputable section
open Set
namespace ArithmeticTopology.GenericReciprocalGeometry
open Classification

structure Facts (D : Set ℂ) : Prop where
  zero : (0:ℂ) ∉ D
  circle : {z:ℂ | ‖z‖=1} ⊆ D
  inverse : ∀ {z:ℂ}, z∈D → z⁻¹∈D
  conj : ∀ {z:ℂ}, z∈D → (starRingEnd ℂ) z∈D

def exterior (D : Set ℂ) : Set ℂ := D ∩ {z:ℂ | 1≤‖z‖}

theorem fold_mem {D:Set ℂ} (hD:Facts D) {z:ℂ} (hz:z∈D) :
    outwardFold z ∈ exterior D := by
  by_cases hn:1≤‖z‖
  · exact ⟨by simpa only [outwardFold,if_pos hn] using hz,
      by simpa only [outwardFold,if_pos hn] using hn⟩
  · have hz0:z≠0 := fun he=>hD.zero (he ▸ hz)
    have hp:0<‖z‖ := norm_pos_iff.mpr hz0
    refine ⟨by simpa only [outwardFold,if_neg hn] using hD.inverse (hD.conj hz),?_⟩
    change 1≤‖outwardFold z‖
    simp only [outwardFold,if_neg hn,norm_inv,Complex.norm_conj]
    exact (one_le_inv₀ hp).mpr (le_of_not_ge hn)

theorem circle_subset_exterior_central {D:Set ℂ} (hD:Facts D) :
    {z:ℂ | ‖z‖=1} ⊆ connectedComponentIn (exterior D) (1:ℂ) := by
  apply GeometricInputs.unit_circle_isConnected.isPreconnected.subset_connectedComponentIn
  · simp
  · intro z hz
    exact ⟨hD.circle hz,hz.ge⟩

theorem fold_component_subset {D:Set ℂ} (hD:Facts D) {z:ℂ} (hz:z∈exterior D) :
    outwardFold '' connectedComponentIn D z ⊆ connectedComponentIn (exterior D) z := by
  have hc : ContinuousOn outwardFold (connectedComponentIn D z) :=
    (continuousOn_outwardFold hD.zero).mono (connectedComponentIn_subset _ _)
  apply (isPreconnected_connectedComponentIn.image outwardFold hc).subset_connectedComponentIn
  · exact ⟨z,mem_connectedComponentIn hz.1,if_pos hz.2⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact fold_mem hD (connectedComponentIn_subset _ _ hw)

theorem noncentral_norm_gt_one {D:Set ℂ} (hD:Facts D) {z:ℂ} (hz:z∈exterior D)
    (hc:connectedComponentIn (exterior D) z ≠ connectedComponentIn (exterior D) (1:ℂ))
    {w:ℂ} (hw:w∈connectedComponentIn D z) : 1<‖w‖ := by
  by_contra hn
  have hn':‖w‖≤1 := le_of_not_gt hn
  obtain ⟨v,hv,hvn⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hw (mem_connectedComponentIn hz.1) continuous_norm.continuousOn ⟨hn',hz.2⟩
  have hv1 : v∈connectedComponentIn (exterior D) (1:ℂ) := circle_subset_exterior_central hD hvn
  have hvz : v∈connectedComponentIn (exterior D) z := by
    have hm := fold_component_subset hD hz (mem_image_of_mem outwardFold hv)
    simpa only [outwardFold,if_pos hvn.ge] using hm
  exact hc ((connectedComponentIn_eq hvz).trans (connectedComponentIn_eq hv1).symm)

theorem noncentral_component_eq {D:Set ℂ} (hD:Facts D) {z:ℂ} (hz:z∈exterior D)
    (hc:connectedComponentIn (exterior D) z ≠ connectedComponentIn (exterior D) (1:ℂ)) :
    connectedComponentIn D z = connectedComponentIn (exterior D) z := by
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz.1)
    intro w hw
    exact ⟨connectedComponentIn_subset _ _ hw,(noncentral_norm_gt_one hD hz hc hw).le⟩
  · exact connectedComponentIn_mono z (fun _ hw=>hw.1)

theorem inverse_component {D:Set ℂ} (hD:Facts D) {z:ℂ} (hz:z∈D) :
    (fun w:ℂ => w⁻¹) '' connectedComponentIn D z = connectedComponentIn D z⁻¹ := by
  have sub (z:ℂ) (hz:z∈D) :
      (fun w:ℂ => w⁻¹) '' connectedComponentIn D z ⊆ connectedComponentIn D z⁻¹ := by
    apply (isPreconnected_connectedComponentIn.image (fun w:ℂ => w⁻¹)
      (continuousOn_inv₀.mono (fun w hw he=>hD.zero (he ▸ connectedComponentIn_subset _ _ hw)))).subset_connectedComponentIn
    · exact mem_image_of_mem _ (mem_connectedComponentIn hz)
    · rintro _ ⟨w,hw,rfl⟩
      exact hD.inverse (connectedComponentIn_subset _ _ hw)
  apply Subset.antisymm (sub z hz)
  intro w hw
  refine ⟨w⁻¹,?_,inv_inv w⟩
  have hs := sub z⁻¹ (hD.inverse hz) (mem_image_of_mem (fun w:ℂ => w⁻¹) hw)
  simpa only [inv_inv] using hs
end ArithmeticTopology.GenericReciprocalGeometry
#print axioms ArithmeticTopology.GenericReciprocalGeometry.fold_mem
#print axioms ArithmeticTopology.GenericReciprocalGeometry.circle_subset_exterior_central
#print axioms ArithmeticTopology.GenericReciprocalGeometry.fold_component_subset
#print axioms ArithmeticTopology.GenericReciprocalGeometry.noncentral_norm_gt_one
#print axioms ArithmeticTopology.GenericReciprocalGeometry.noncentral_component_eq
#print axioms ArithmeticTopology.GenericReciprocalGeometry.inverse_component
