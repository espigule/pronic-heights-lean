import ArithmeticTopology.GenericReciprocalCollar

/-! The annular collar gives a literal bijection between the open and closed
exterior component families. The resulting count is stated for the actual
open exterior core used in the paper. -/
noncomputable section
open Set
namespace ArithmeticTopology.GenericReciprocalCorrespondence
open GenericReciprocalGeometry GenericReciprocalFamilies GenericReciprocalCollar

def restrictComponent (D : Set ℂ) (B : Set ℂ) : Set ℂ := B ∩ openSide D

theorem image_components {D : Set ℂ} (hh : Facts D) {b : ℝ} (hb : 1 < b)
    (hcollar : ∀z:ℂ, 1<‖z‖ → ‖z‖<b → z∈D) :
    restrictComponent D '' components (GenericReciprocalGeometry.exterior D) =
      components (openSide D) := by
  ext B
  constructor
  · rintro ⟨C,⟨z,hz,rfl⟩,rfl⟩
    obtain ⟨w,hw,hwE⟩ := component_meets_open hh hb hcollar hz
    refine ⟨w,hwE,?_⟩
    rw [restrictComponent, connectedComponentIn_eq hw]
    exact (component_inter_eq hh hb hcollar hwE).symm
  · rintro ⟨z,hz,rfl⟩
    refine ⟨connectedComponentIn (GenericReciprocalGeometry.exterior D) z,
      ⟨z,⟨hz.1,(show 1 < ‖z‖ from hz.2).le⟩,rfl⟩,?_⟩
    exact component_inter_eq hh hb hcollar hz

theorem restrict_injOn {D : Set ℂ} (hh : Facts D) {b : ℝ} (hb : 1 < b)
    (hcollar : ∀z:ℂ, 1<‖z‖ → ‖z‖<b → z∈D) :
    Set.InjOn (restrictComponent D) (components (GenericReciprocalGeometry.exterior D)) := by
  rintro B ⟨z,hz,rfl⟩ C ⟨w,hw,rfl⟩ he
  obtain ⟨u,hu,huE⟩ := component_meets_open hh hb hcollar hz
  have hu' : u ∈ connectedComponentIn (GenericReciprocalGeometry.exterior D) w := by
    have H : u ∈ restrictComponent D
        (connectedComponentIn (GenericReciprocalGeometry.exterior D) z) := ⟨hu,huE⟩
    exact (he ▸ H).1
  exact (connectedComponentIn_eq hu).trans (connectedComponentIn_eq hu').symm

theorem finite_iff {D : Set ℂ} (hh : Facts D) {b : ℝ} (hb : 1 < b)
    (hcollar : ∀z:ℂ, 1<‖z‖ → ‖z‖<b → z∈D) :
    (components (openSide D)).Finite ↔
      (components (GenericReciprocalGeometry.exterior D)).Finite := by
  rw [← image_components hh hb hcollar]
  exact finite_image_iff (restrict_injOn hh hb hcollar)

theorem ncard_eq {D : Set ℂ} (hh : Facts D) {b : ℝ} (hb : 1 < b)
    (hcollar : ∀z:ℂ, 1<‖z‖ → ‖z‖<b → z∈D) :
    (components (openSide D)).ncard =
      (components (GenericReciprocalGeometry.exterior D)).ncard := by
  rw [← image_components hh hb hcollar]
  exact ncard_image_of_injOn (restrict_injOn hh hb hcollar)

/-- If the actual open exterior core has `m` components, its whole-plane core
has exactly `2*m-1` components. No local-connectedness premise is required. -/
theorem finite_component_count {D : Set ℂ} (hh : Facts D) {b : ℝ} (hb : 1 < b)
    (hcollar : ∀z:ℂ, 1<‖z‖ → ‖z‖<b → z∈D)
    (hf : (components (openSide D)).Finite) :
    (components (D)).Finite ∧
    (components (D)).ncard =
      2 * (components (openSide D)).ncard - 1 := by
  have H := GenericReciprocalCount.finite_component_count hh ((finite_iff hh hb hcollar).mp hf)
  simpa only [ncard_eq hh hb hcollar] using H

end ArithmeticTopology.GenericReciprocalCorrespondence
#print axioms ArithmeticTopology.GenericReciprocalCorrespondence.image_components
#print axioms ArithmeticTopology.GenericReciprocalCorrespondence.restrict_injOn
#print axioms ArithmeticTopology.GenericReciprocalCorrespondence.finite_iff
#print axioms ArithmeticTopology.GenericReciprocalCorrespondence.ncard_eq
#print axioms ArithmeticTopology.GenericReciprocalCorrespondence.finite_component_count
