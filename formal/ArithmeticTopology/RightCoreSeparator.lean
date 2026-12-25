import ArithmeticTopology.FiveComponents

/-! Separator data retaining the right exterior region needed for component counts. -/
noncomputable section
open Set
namespace ArithmeticTopology.RightCoreSeparator

def HasRightSeparator (h : ℤ) : Prop :=
  ∃ u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
    u ⊆ {z : ℂ | 1 < z.re} ∧ ∃ z ∈ coreClosure h, z ∈ u

theorem hasCoreSeparator {h : ℤ} (hh : 1 ≤ h) (hs : HasRightSeparator h) :
    Classification.HasCoreSeparator h := by
  obtain ⟨u, hu, hf, hr, z, hz, hzu⟩ := hs
  refine ⟨u, hu, hf, z, 1, hz, hzu,
    GeometricInputs.unit_circle_subset_coreClosure hh (by simp), ?_⟩
  intro h1
  have hh := hr h1
  simp at hh

theorem five_components {h : ℤ} (hh : 1 ≤ h) (hs : HasRightSeparator h) :
    ∃ p : Fin 5 → ℂ, (∀ i, p i ∈ coreClosure h) ∧
      Function.Injective (fun i => connectedComponentIn (coreClosure h) (p i)) := by
  obtain ⟨u, hu, hf, hr, z, hz, hzu⟩ := hs
  exact FiveComponents.actual_core_five_components hh hu hf hr hz hzu

end ArithmeticTopology.RightCoreSeparator
#print axioms ArithmeticTopology.RightCoreSeparator.hasCoreSeparator
#print axioms ArithmeticTopology.RightCoreSeparator.five_components
