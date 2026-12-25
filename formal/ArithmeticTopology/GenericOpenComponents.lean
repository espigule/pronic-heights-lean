import ArithmeticTopology.GenericReciprocalCorrespondence

noncomputable section
open Set
namespace ArithmeticTopology.GenericOpenComponents
open GenericReciprocalGeometry GenericReciprocalFamilies GenericReciprocalCollar
open GenericReciprocalCorrespondence

def centralOpen (D:Set ℂ) : Set ℂ :=
  connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ) ∩ openSide D

theorem centralOpen_component {D:Set ℂ} (hD:Facts D) {b:ℝ} (hb:1<b)
    (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D) : centralOpen D∈components (openSide D) := by
  rw [←image_components hD hb hcollar]
  exact ⟨connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ),
    ⟨1,⟨hD.circle (by simp),by simp⟩,rfl⟩,rfl⟩

theorem restriction_fixed {D:Set ℂ} (hD:Facts D) {B:Set ℂ} (hB:B∈noncentral D) :
    restrictComponent D B=B := by
  apply inter_eq_left.mpr
  obtain ⟨⟨z,hz,he⟩,hc⟩:=hB
  intro w hw
  refine ⟨(connectedComponentIn_subset _ _ (he.symm ▸ hw)).1,?_⟩
  exact (noncentral_norm hD ⟨⟨z,hz,he⟩,hc⟩).2.1 w hw

theorem noncentral_eq_open {D:Set ℂ} (hD:Facts D) {b:ℝ} (hb:1<b)
    (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D) :
    noncentral D=components (openSide D) \ {centralOpen D} := by
  have hc:connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ)∈
      components (GenericReciprocalGeometry.exterior D) :=
    ⟨1,⟨hD.circle (by simp),by simp⟩,rfl⟩
  ext B
  constructor
  · intro hB
    refine ⟨?_,?_⟩
    · rw [←image_components hD hb hcollar]
      exact ⟨B,hB.1,restriction_fixed hD hB⟩
    · intro he
      have he' : restrictComponent D B=restrictComponent D
          (connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ)) := by
        rw [restriction_fixed hD hB]
        exact he
      exact hB.2 (restrict_injOn hD hb hcollar hB.1 hc he')
  · rintro ⟨hB,hne⟩
    rw [←image_components hD hb hcollar] at hB
    obtain ⟨C,hC,hCB⟩:=hB
    have hn:C≠connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ) := by
      intro he
      subst C
      exact hne hCB.symm
    have hCN:C∈noncentral D := ⟨hC,hn⟩
    have he:C=B := (restriction_fixed hD hCN).symm.trans hCB
    exact he ▸ hCN

theorem central_closed_eq {D:Set ℂ} (hD:Facts D) :
    connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ) =
      centralOpen D ∪ {z:ℂ | ‖z‖=1} := by
  ext z
  constructor
  · intro hz
    by_cases hn:1<‖z‖
    · exact Or.inl ⟨hz,⟨(connectedComponentIn_subset _ _ hz).1,hn⟩⟩
    · exact Or.inr (le_antisymm (le_of_not_gt hn) (connectedComponentIn_subset _ _ hz).2)
  · rintro (hz|hz)
    · exact hz.1
    · exact circle_subset_exterior_central hD hz

theorem inverse_circle : inverseSet {z:ℂ | ‖z‖=1}={z:ℂ | ‖z‖=1} := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change ‖w⁻¹‖=1
    rw [norm_inv,hw,inv_one]
  · intro hz
    refine ⟨z⁻¹,?_,inv_inv z⟩
    change ‖z⁻¹‖=1
    rw [norm_inv,hz,inv_one]

theorem central_whole_eq {D:Set ℂ} (hD:Facts D) :
    connectedComponentIn D (1:ℂ) = centralOpen D ∪ {z:ℂ | ‖z‖=1} ∪ inverseSet (centralOpen D) := by
  rw [GenericReciprocalCentral.central_component_eq hD,central_closed_eq hD]
  change (centralOpen D ∪ {z:ℂ | ‖z‖=1}) ∪ inverseSet (centralOpen D ∪ {z:ℂ | ‖z‖=1}) = _
  rw [inverseSet,image_union]
  change (centralOpen D ∪ {z:ℂ | ‖z‖=1}) ∪ (inverseSet (centralOpen D) ∪ inverseSet {z:ℂ | ‖z‖=1}) = _
  rw [inverse_circle]
  ext z
  simp only [mem_union]
  tauto

theorem components_eq_open {D:Set ℂ} (hD:Facts D) {b:ℝ} (hb:1<b)
    (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D) :
    components D = insert (centralOpen D ∪ {z:ℂ | ‖z‖=1} ∪ inverseSet (centralOpen D))
      ((components (openSide D) \ {centralOpen D}) ∪
        inverseSet '' (components (openSide D) \ {centralOpen D})) := by
  rw [components_eq hD,noncentral_eq_open hD hb hcollar,central_whole_eq hD]

end ArithmeticTopology.GenericOpenComponents
#print axioms ArithmeticTopology.GenericOpenComponents.centralOpen_component
#print axioms ArithmeticTopology.GenericOpenComponents.restriction_fixed
#print axioms ArithmeticTopology.GenericOpenComponents.noncentral_eq_open
#print axioms ArithmeticTopology.GenericOpenComponents.central_closed_eq
#print axioms ArithmeticTopology.GenericOpenComponents.inverse_circle
#print axioms ArithmeticTopology.GenericOpenComponents.central_whole_eq
#print axioms ArithmeticTopology.GenericOpenComponents.components_eq_open
