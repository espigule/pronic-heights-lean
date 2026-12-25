import ArithmeticTopology.GenericReciprocalGluing
import ArithmeticTopology.GenericOpenComponents
import ArithmeticTopology.GenericComponentConnectedness

/-! Literal arbitrary-set reciprocal gluing: the complete component family,
connectedness equivalence, and finite component count. -/
noncomputable section
open Set
namespace ArithmeticTopology.GenericReciprocalLemma
open Classification GenericReciprocalGeometry GenericReciprocalFamilies
open GenericReciprocalGluing GenericOpenComponents GenericComponentConnectedness
open GenericReciprocalCollar

def central (K:Set ℂ) : Set ℂ := centralOpen (glued K)

theorem central_is_component {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b) :
    central K ∈ components K := by
  have hc:=centralOpen_component (glued_facts hK) hK.radius
    (fun z hl hr => glued_collar hK hl hr)
  simpa only [openSide_eq hK,central] using hc

/-- All components, including every noncentral exterior component and its
reciprocal, with precisely one merged central component. -/
theorem components_eq {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b) :
    components (glued K) = insert (central K ∪ circle ∪ inverseSet (central K))
      ((components K \ {central K}) ∪ inverseSet '' (components K \ {central K})) := by
  have he:=components_eq_open (glued_facts hK) hK.radius
    (fun z hl hr => glued_collar hK hl hr)
  simpa only [openSide_eq hK,central,circle] using he

theorem fold_image_eq {D:Set ℂ} (hD:Facts D) :
    outwardFold '' D=GenericReciprocalGeometry.exterior D := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact fold_mem hD hz
  · intro z hz
    exact ⟨z,hz.1,if_pos hz.2⟩

/-- Reciprocal gluing preserves connectedness in both directions. -/
theorem connected_iff {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b) :
    IsConnected (glued K) ↔ IsConnected K := by
  constructor
  · intro hD
    have he:IsConnected (GenericReciprocalGeometry.exterior (glued K)) := by
      rw [←fold_image_eq (glued_facts hK)]
      exact hD.image outwardFold (continuousOn_outwardFold (glued_facts hK).zero)
    have hn:=GenericReciprocalCorrespondence.ncard_eq (glued_facts hK) hK.radius
      (fun z hl hr=>glued_collar hK hl hr)
    rw [openSide_eq hK,ncard_eq_one_iff.mpr he] at hn
    exact ncard_eq_one_iff.mp hn
  · intro hKc
    have hc:components K={K} := components_eq_singleton_iff.mpr hKc
    have hf:(components K).Finite := by rw [hc];exact finite_singleton K
    have hn: (components (glued K)).ncard=1 := by
      have H:=(GenericReciprocalGluing.finite_component_count hK hf).2
      simpa only [hc,ncard_singleton] using H
    exact ncard_eq_one_iff.mp hn

/-- The manuscript finite count, now with the explicit whole component family
and connectedness equivalence available in the same generality. -/
theorem finite_component_count {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b)
    (hf:(components K).Finite) :
    (components (glued K)).Finite ∧ (components (glued K)).ncard=2*(components K).ncard-1 :=
  GenericReciprocalGluing.finite_component_count hK hf

end ArithmeticTopology.GenericReciprocalLemma
#print axioms ArithmeticTopology.GenericReciprocalLemma.central_is_component
#print axioms ArithmeticTopology.GenericReciprocalLemma.components_eq
#print axioms ArithmeticTopology.GenericReciprocalLemma.fold_image_eq
#print axioms ArithmeticTopology.GenericReciprocalLemma.connected_iff
#print axioms ArithmeticTopology.GenericReciprocalLemma.finite_component_count
