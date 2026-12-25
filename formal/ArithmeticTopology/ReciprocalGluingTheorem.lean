import ArithmeticTopology.GenericCentralCollar

/-! A single target covering the general reciprocal-gluing lemma, including
its designated annular component, all components, connectedness and2m-1 count. -/
noncomputable section
open Set
namespace ArithmeticTopology.ReciprocalGluingTheorem
open GenericReciprocalFamilies GenericReciprocalGluing GenericReciprocalLemma

/-- The exact topological gluing lemma. The manuscript's additional boundedness
and relative-closedness assumptions can be omitted from this stronger statement. -/
theorem reciprocal_gluing (K:Set ℂ) (b:ℝ)
    (hout:∀z∈K,1<‖z‖)
    (hconj:∀z∈K,(starRingEnd ℂ) z∈K)
    (hb:1<b) (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈K) :
    ∃K0:Set ℂ, K0∈components K ∧ {z:ℂ | 1<‖z‖ ∧ ‖z‖<b}⊆K0 ∧
      components (K∪{z:ℂ | ‖z‖=1}∪(fun z:ℂ=>z⁻¹) '' K) =
        insert (K0∪{z:ℂ | ‖z‖=1}∪(fun z:ℂ=>z⁻¹) '' K0)
          ((components K \ {K0})∪(fun B:Set ℂ=>(fun z:ℂ=>z⁻¹) '' B) '' (components K \ {K0})) ∧
      (IsConnected (K∪{z:ℂ | ‖z‖=1}∪(fun z:ℂ=>z⁻¹) '' K) ↔ IsConnected K) ∧
      ((components K).Finite →
        (components (K∪{z:ℂ | ‖z‖=1}∪(fun z:ℂ=>z⁻¹) '' K)).Finite ∧
        (components (K∪{z:ℂ | ‖z‖=1}∪(fun z:ℂ=>z⁻¹) '' K)).ncard=2*(components K).ncard-1) := by
  let hK:ExteriorFacts K b := ⟨fun hz=>hout _ hz,fun hz=>hconj _ hz,hb,hcollar⟩
  refine ⟨central K,central_is_component hK,GenericCentralCollar.collar_subset_central hK,?_,?_,?_⟩
  · exact GenericReciprocalLemma.components_eq hK
  · exact GenericReciprocalLemma.connected_iff hK
  · exact GenericReciprocalLemma.finite_component_count hK

end ArithmeticTopology.ReciprocalGluingTheorem
#print axioms ArithmeticTopology.ReciprocalGluingTheorem.reciprocal_gluing
