import ArithmeticTopology.GenericReciprocalCentral

noncomputable section
open Set
namespace ArithmeticTopology.GenericReciprocalFamilies
open Classification GenericReciprocalGeometry GenericReciprocalCentral

def components (S:Set ℂ) : Set (Set ℂ) := {B | ∃z∈S,connectedComponentIn S z=B}
def inverseSet (B:Set ℂ) : Set ℂ := (fun z:ℂ => z⁻¹) '' B
def noncentral (D:Set ℂ) : Set (Set ℂ) :=
  components (GenericReciprocalGeometry.exterior D) \ {connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ)}

private theorem outer_central_global {D:Set ℂ} {z:ℂ} (hz:z∈GenericReciprocalGeometry.exterior D)
    (hc:connectedComponentIn (GenericReciprocalGeometry.exterior D) z =
      connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ)) :
    connectedComponentIn (D) z = connectedComponentIn (D) (1:ℂ) := by
  have hm : z∈connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ) := hc ▸ mem_connectedComponentIn hz
  exact (connectedComponentIn_eq (connectedComponentIn_mono (1:ℂ) (fun _ hw=>hw.1) hm)).symm

/-- Exhaustive classification of actual whole-core components by the two
closed exterior copies, with exactly one shared central component. -/
theorem component_cases {D:Set ℂ} (hh:Facts D) {z:ℂ} (hz:z∈D) :
    connectedComponentIn (D) z=connectedComponentIn (D) (1:ℂ) ∨
    ∃B∈noncentral D,connectedComponentIn (D) z=B ∨
      connectedComponentIn (D) z=inverseSet B := by
  by_cases hn:1≤‖z‖
  · have he : z∈GenericReciprocalGeometry.exterior D := ⟨hz,hn⟩
    by_cases hc:connectedComponentIn (GenericReciprocalGeometry.exterior D) z=connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ)
    · exact Or.inl (outer_central_global he hc)
    · exact Or.inr ⟨connectedComponentIn (GenericReciprocalGeometry.exterior D) z,⟨⟨z,he,rfl⟩,hc⟩,
        Or.inl (noncentral_component_eq hh he hc)⟩
  · have hz0 : z≠0 := fun he=>hh.zero (he ▸ hz)
    have he : z⁻¹∈GenericReciprocalGeometry.exterior D := by
      refine ⟨hh.inverse hz,?_⟩
      change 1≤‖z⁻¹‖
      rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hz0)]
      exact (lt_of_not_ge hn).le
    by_cases hc:connectedComponentIn (GenericReciprocalGeometry.exterior D) z⁻¹=connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ)
    · apply Or.inl
      have hg:=outer_central_global he hc
      calc
        connectedComponentIn (D) z = inverseSet (connectedComponentIn (D) z⁻¹) := by
          simpa only [inverseSet,inv_inv] using (inverse_component hh he.1).symm
        _ = inverseSet (connectedComponentIn (D) (1:ℂ)) := congrArg inverseSet hg
        _ = connectedComponentIn (D) (1:ℂ) := by
          simpa only [inverseSet,inv_one] using inverse_component hh
            (hh.circle (by simp : ‖(1:ℂ)‖=1))
    · refine Or.inr ⟨connectedComponentIn (GenericReciprocalGeometry.exterior D) z⁻¹,⟨⟨z⁻¹,he,rfl⟩,hc⟩,Or.inr ?_⟩
      simpa only [inverseSet,inv_inv] using (inverse_noncentral_component hh he hc).1

theorem components_eq {D:Set ℂ} (hh:Facts D) :
    components (D) = insert (connectedComponentIn (D) (1:ℂ))
      (noncentral D ∪ inverseSet '' noncentral D) := by
  ext B
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases component_cases hh hz with hc|⟨B,hB,hc|hc⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl (hc ▸ hB))
    · exact Or.inr (Or.inr ⟨B,hB,hc.symm⟩)
  · rintro (he|hB|⟨C,hC,rfl⟩)
    · refine ⟨1,hh.circle (by simp),he.symm⟩
    · obtain ⟨⟨z,hz,rfl⟩,hc⟩:=hB
      exact ⟨z,hz.1,noncentral_component_eq hh hz hc⟩
    · obtain ⟨⟨z,hz,rfl⟩,hc⟩:=hC
      exact ⟨z⁻¹,hh.inverse hz.1,(inverse_noncentral_component hh hz hc).1⟩

theorem noncentral_norm {D:Set ℂ} (hh:Facts D) {B:Set ℂ} (hB:B∈noncentral D) :
    B.Nonempty ∧ (∀z∈B,1<‖z‖) ∧ (∀z∈inverseSet B,‖z‖<1) := by
  obtain ⟨⟨z,hz,rfl⟩,hc⟩:=hB
  refine ⟨⟨z,mem_connectedComponentIn hz⟩,?_,?_⟩
  · intro w hw
    exact noncentral_norm_gt_one hh hz hc ((noncentral_component_eq hh hz hc).symm ▸ hw)
  · intro w hw
    exact (inverse_noncentral_component hh hz hc).2 w ((inverse_noncentral_component hh hz hc).1.symm ▸ hw)
end ArithmeticTopology.GenericReciprocalFamilies
#print axioms ArithmeticTopology.GenericReciprocalFamilies.component_cases
#print axioms ArithmeticTopology.GenericReciprocalFamilies.components_eq
#print axioms ArithmeticTopology.GenericReciprocalFamilies.noncentral_norm
