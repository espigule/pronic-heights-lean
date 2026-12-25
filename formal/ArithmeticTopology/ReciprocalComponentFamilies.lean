import ArithmeticTopology.ReciprocalCentralComponent

noncomputable section
open Set
namespace ArithmeticTopology.ReciprocalComponentFamilies
open Classification ReciprocalComponentGeometry ReciprocalCentralComponent

def components (S:Set ℂ) : Set (Set ℂ) := {B | ∃z∈S,connectedComponentIn S z=B}
def inverseSet (B:Set ℂ) : Set ℂ := (fun z:ℂ => z⁻¹) '' B
def noncentral (h:ℤ) : Set (Set ℂ) :=
  components (closedExteriorCore h) \ {connectedComponentIn (closedExteriorCore h) (1:ℂ)}

private theorem outer_central_global {h:ℤ} {z:ℂ} (hz:z∈closedExteriorCore h)
    (hc:connectedComponentIn (closedExteriorCore h) z =
      connectedComponentIn (closedExteriorCore h) (1:ℂ)) :
    connectedComponentIn (coreClosure h) z = connectedComponentIn (coreClosure h) (1:ℂ) := by
  have hm : z∈connectedComponentIn (closedExteriorCore h) (1:ℂ) := hc ▸ mem_connectedComponentIn hz
  exact (connectedComponentIn_eq (connectedComponentIn_mono (1:ℂ) (fun _ hw=>hw.1) hm)).symm

/-- Exhaustive classification of actual whole-core components by the two
closed exterior copies, with exactly one shared central component. -/
theorem component_cases {h:ℤ} (hh:1≤h) {z:ℂ} (hz:z∈coreClosure h) :
    connectedComponentIn (coreClosure h) z=connectedComponentIn (coreClosure h) (1:ℂ) ∨
    ∃B∈noncentral h,connectedComponentIn (coreClosure h) z=B ∨
      connectedComponentIn (coreClosure h) z=inverseSet B := by
  by_cases hn:1≤‖z‖
  · have he : z∈closedExteriorCore h := ⟨hz,hn⟩
    by_cases hc:connectedComponentIn (closedExteriorCore h) z=connectedComponentIn (closedExteriorCore h) (1:ℂ)
    · exact Or.inl (outer_central_global he hc)
    · exact Or.inr ⟨connectedComponentIn (closedExteriorCore h) z,⟨⟨z,he,rfl⟩,hc⟩,
        Or.inl (noncentral_component_eq hh he hc)⟩
  · have hz0 : z≠0 := fun he=>zero_not_mem_core (by omega) (he ▸ hz)
    have he : z⁻¹∈closedExteriorCore h := by
      refine ⟨(coreClosure_inv_iff h z).mpr hz,?_⟩
      change 1≤‖z⁻¹‖
      rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hz0)]
      exact (lt_of_not_ge hn).le
    by_cases hc:connectedComponentIn (closedExteriorCore h) z⁻¹=connectedComponentIn (closedExteriorCore h) (1:ℂ)
    · apply Or.inl
      have hg:=outer_central_global he hc
      calc
        connectedComponentIn (coreClosure h) z = inverseSet (connectedComponentIn (coreClosure h) z⁻¹) := by
          simpa only [inverseSet,inv_inv] using (inverse_component (by omega) he.1).symm
        _ = inverseSet (connectedComponentIn (coreClosure h) (1:ℂ)) := congrArg inverseSet hg
        _ = connectedComponentIn (coreClosure h) (1:ℂ) := by
          simpa only [inverseSet,inv_one] using inverse_component (by omega : 0≤h)
            (GeometricInputs.unit_circle_subset_coreClosure hh (by simp : ‖(1:ℂ)‖=1))
    · refine Or.inr ⟨connectedComponentIn (closedExteriorCore h) z⁻¹,⟨⟨z⁻¹,he,rfl⟩,hc⟩,Or.inr ?_⟩
      simpa only [inverseSet,inv_inv] using (inverse_noncentral_component hh he hc).1

theorem components_eq {h:ℤ} (hh:1≤h) :
    components (coreClosure h) = insert (connectedComponentIn (coreClosure h) (1:ℂ))
      (noncentral h ∪ inverseSet '' noncentral h) := by
  ext B
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases component_cases hh hz with hc|⟨B,hB,hc|hc⟩
    · exact Or.inl hc
    · exact Or.inr (Or.inl (hc ▸ hB))
    · exact Or.inr (Or.inr ⟨B,hB,hc.symm⟩)
  · rintro (he|hB|⟨C,hC,rfl⟩)
    · refine ⟨1,GeometricInputs.unit_circle_subset_coreClosure hh (by simp),he.symm⟩
    · obtain ⟨⟨z,hz,rfl⟩,hc⟩:=hB
      exact ⟨z,hz.1,noncentral_component_eq hh hz hc⟩
    · obtain ⟨⟨z,hz,rfl⟩,hc⟩:=hC
      exact ⟨z⁻¹,(coreClosure_inv_iff h z).mpr hz.1,(inverse_noncentral_component hh hz hc).1⟩

theorem noncentral_norm {h:ℤ} (hh:1≤h) {B:Set ℂ} (hB:B∈noncentral h) :
    B.Nonempty ∧ (∀z∈B,1<‖z‖) ∧ (∀z∈inverseSet B,‖z‖<1) := by
  obtain ⟨⟨z,hz,rfl⟩,hc⟩:=hB
  refine ⟨⟨z,mem_connectedComponentIn hz⟩,?_,?_⟩
  · intro w hw
    exact noncentral_norm_gt_one hh hz hc ((noncentral_component_eq hh hz hc).symm ▸ hw)
  · intro w hw
    exact (inverse_noncentral_component hh hz hc).2 w ((inverse_noncentral_component hh hz hc).1.symm ▸ hw)
end ArithmeticTopology.ReciprocalComponentFamilies
#print axioms ArithmeticTopology.ReciprocalComponentFamilies.component_cases
#print axioms ArithmeticTopology.ReciprocalComponentFamilies.components_eq
#print axioms ArithmeticTopology.ReciprocalComponentFamilies.noncentral_norm
