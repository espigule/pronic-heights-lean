import ArithmeticTopology.ExteriorComponentCollar

/-! The annular collar gives a literal bijection between the open and closed
exterior component families. The resulting count is stated for the actual
open exterior core used in the paper. -/
noncomputable section
open Set
namespace ArithmeticTopology.ExteriorComponentCorrespondence
open Classification AntennaDeformation ReciprocalComponentFamilies ExteriorComponentCollar

def restrictComponent (h : ℤ) (B : Set ℂ) : Set ℂ := B ∩ exteriorCore h

theorem image_components {h : ℕ} (hh : 1 ≤ h) :
    restrictComponent (h:ℤ) '' components (closedExteriorCore (h:ℤ)) =
      components (exteriorCore (h:ℤ)) := by
  ext B
  constructor
  · rintro ⟨C,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨w,hw,hwE⟩ := component_meets_open hh hz
    refine ⟨w,hwE,?_⟩
    rw [restrictComponent, connectedComponentIn_eq hw]
    exact (component_inter_eq hh hwE).symm
  · rintro ⟨z,hz,rfl⟩
    refine ⟨connectedComponentIn (closedExteriorCore (h:ℤ)) z,
      ⟨z,⟨hz.1,(show 1 < ‖z‖ from hz.2).le⟩,rfl⟩,?_⟩
    exact component_inter_eq hh hz

theorem restrict_injOn {h : ℕ} (hh : 1 ≤ h) :
    Set.InjOn (restrictComponent (h:ℤ)) (components (closedExteriorCore (h:ℤ))) := by
  rintro B ⟨z,hz,rfl⟩ C ⟨w,hw,rfl⟩ he
  obtain ⟨u,hu,huE⟩ := component_meets_open hh hz
  have hu' : u ∈ connectedComponentIn (closedExteriorCore (h:ℤ)) w := by
    have H : u ∈ restrictComponent (h:ℤ)
        (connectedComponentIn (closedExteriorCore (h:ℤ)) z) := ⟨hu,huE⟩
    exact (he ▸ H).1
  exact (connectedComponentIn_eq hu).trans (connectedComponentIn_eq hu').symm

theorem finite_iff {h : ℕ} (hh : 1 ≤ h) :
    (components (exteriorCore (h:ℤ))).Finite ↔
      (components (closedExteriorCore (h:ℤ))).Finite := by
  rw [← image_components hh]
  exact finite_image_iff (restrict_injOn hh)

theorem ncard_eq {h : ℕ} (hh : 1 ≤ h) :
    (components (exteriorCore (h:ℤ))).ncard =
      (components (closedExteriorCore (h:ℤ))).ncard := by
  rw [← image_components hh]
  exact ncard_image_of_injOn (restrict_injOn hh)

/-- If the actual open exterior core has `m` components, its whole-plane core
has exactly `2*m-1` components. No local-connectedness premise is required. -/
theorem finite_component_count {h : ℕ} (hh : 1 ≤ h)
    (hf : (components (exteriorCore (h:ℤ))).Finite) :
    (components (coreClosure (h:ℤ))).Finite ∧
    (components (coreClosure (h:ℤ))).ncard =
      2 * (components (exteriorCore (h:ℤ))).ncard - 1 := by
  have H := ReciprocalComponentCount.finite_component_count
    (show (1:ℤ) ≤ h by exact_mod_cast hh) ((finite_iff hh).mp hf)
  simpa only [ncard_eq hh] using H

end ArithmeticTopology.ExteriorComponentCorrespondence
#print axioms ArithmeticTopology.ExteriorComponentCorrespondence.image_components
#print axioms ArithmeticTopology.ExteriorComponentCorrespondence.restrict_injOn
#print axioms ArithmeticTopology.ExteriorComponentCorrespondence.finite_iff
#print axioms ArithmeticTopology.ExteriorComponentCorrespondence.ncard_eq
#print axioms ArithmeticTopology.ExteriorComponentCorrespondence.finite_component_count
