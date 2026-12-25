import ArithmeticTopology.ReciprocalComponentFamilies
import Mathlib.Data.Set.Card

noncomputable section
open Set
namespace ArithmeticTopology.ReciprocalComponentCount
open Classification ReciprocalComponentFamilies

theorem inverseSet_injective : Function.Injective inverseSet := by
  have hi (B:Set ℂ) : inverseSet (inverseSet B)=B := by
    simp [inverseSet,image_image,Function.comp_def]
  intro B C he
  have hh:=congrArg inverseSet he
  simpa only [hi] using hh

theorem noncentral_copies_disjoint {h:ℤ} (hh:1≤h) :
    Disjoint (noncentral h) (inverseSet '' noncentral h) := by
  apply Set.disjoint_left.mpr
  rintro B hB ⟨C,hC,he⟩
  obtain ⟨z,hz⟩:=(noncentral_norm hh hB).1
  have hi : z∈inverseSet C := he.symm ▸ hz
  have hn := (noncentral_norm hh hB).2.1 z hz
  exact (not_lt_of_ge hn.le) ((noncentral_norm hh hC).2.2 z hi)

theorem central_not_in_copies {h:ℤ} (hh:1≤h) :
    connectedComponentIn (coreClosure h) (1:ℂ) ∉ noncentral h∪inverseSet '' noncentral h := by
  have h1:(1:ℂ)∈connectedComponentIn (coreClosure h) (1:ℂ) :=
    mem_connectedComponentIn (GeometricInputs.unit_circle_subset_coreClosure hh (by simp))
  rintro (hc|⟨B,hB,he⟩)
  · have hn:1<‖(1:ℂ)‖ := (noncentral_norm hh hc).2.1 1 h1
    simp at hn
  · have hn:‖(1:ℂ)‖<1 := (noncentral_norm hh hB).2.2 1 (he.symm ▸ h1)
    simp at hn

/-- The exact finite component count for the actual whole core and its
closed exterior. No local-connectedness hypothesis is needed. -/
theorem finite_component_count {h:ℤ} (hh:1≤h)
    (hf:(components (closedExteriorCore h)).Finite) :
    (components (coreClosure h)).Finite ∧
    (components (coreClosure h)).ncard=2*(components (closedExteriorCore h)).ncard-1 := by
  have hN:(noncentral h).Finite := hf.diff
  have hI:(inverseSet '' noncentral h).Finite := hN.image _
  have hC : connectedComponentIn (closedExteriorCore h) (1:ℂ)∈components (closedExteriorCore h) :=
    ⟨1,⟨GeometricInputs.unit_circle_subset_coreClosure hh (by simp),by simp⟩,rfl⟩
  have hE : (components (closedExteriorCore h)).ncard=(noncentral h).ncard+1 := by
    rw [←insert_eq_of_mem hC,←insert_diff_singleton]
    exact ncard_insert_of_not_mem (by simp) hf.diff
  rw [components_eq hh]
  refine ⟨(hN.union hI).insert _,?_⟩
  rw [ncard_insert_of_not_mem (central_not_in_copies hh) (hN.union hI),
    ncard_union_eq (noncentral_copies_disjoint hh) hN hI,
    ncard_image_of_injective _ inverseSet_injective,hE]
  omega
end ArithmeticTopology.ReciprocalComponentCount
#print axioms ArithmeticTopology.ReciprocalComponentCount.inverseSet_injective
#print axioms ArithmeticTopology.ReciprocalComponentCount.noncentral_copies_disjoint
#print axioms ArithmeticTopology.ReciprocalComponentCount.central_not_in_copies
#print axioms ArithmeticTopology.ReciprocalComponentCount.finite_component_count
