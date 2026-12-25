import ArithmeticTopology.GenericReciprocalCorrespondence

/-! The general reciprocal-gluing construction of the manuscript.
Its component theorems require only an exterior set, conjugation symmetry,
and a nonempty annular collar. Boundedness and relative closedness are not
needed for these conclusions. -/
noncomputable section
open Set
namespace ArithmeticTopology.GenericReciprocalGluing
open GenericReciprocalGeometry GenericReciprocalFamilies GenericReciprocalCollar

def circle : Set ℂ := {z:ℂ | ‖z‖=1}
def glued (K:Set ℂ) : Set ℂ := K ∪ circle ∪ inverseSet K

structure ExteriorFacts (K:Set ℂ) (b:ℝ) : Prop where
  outside : ∀ {z:ℂ}, z∈K → 1<‖z‖
  conj : ∀ {z:ℂ}, z∈K → (starRingEnd ℂ) z∈K
  radius : 1<b
  collar : ∀z:ℂ, 1<‖z‖ → ‖z‖<b → z∈K

theorem glued_facts {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b) : Facts (glued K) := by
  constructor
  · rintro ((h0|h0)|⟨z,hz,he⟩)
    · have hn:=hK.outside h0
      norm_num at hn
    · simp [circle] at h0
    · have hz0:z=0 := inv_eq_zero.mp he
      have hn:=hK.outside hz
      norm_num [hz0] at hn
  · intro z hz
    exact Or.inl (Or.inr hz)
  · intro z hz
    rcases hz with (hz|hz)|⟨w,hw,rfl⟩
    · exact Or.inr ⟨z,hz,rfl⟩
    · exact Or.inl (Or.inr (by change ‖z⁻¹‖=1;rw [norm_inv,hz,inv_one]))
    · simpa only [inv_inv] using (show w∈glued K from Or.inl (Or.inl hw))
  · intro z hz
    rcases hz with (hz|hz)|⟨w,hw,rfl⟩
    · exact Or.inl (Or.inl (hK.conj hz))
    · exact Or.inl (Or.inr (by simpa [circle] using hz))
    · exact Or.inr ⟨(starRingEnd ℂ) w,hK.conj hw,by simp⟩

theorem glued_collar {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b)
    {z:ℂ} (hl:1<‖z‖) (hr:‖z‖<b) : z∈glued K := Or.inl (Or.inl (hK.collar z hl hr))

theorem openSide_eq {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b) : openSide (glued K)=K := by
  ext z
  constructor
  · rintro ⟨(hz|hz)|⟨w,hw,rfl⟩,hn⟩
    · exact hz
    · exact False.elim ((ne_of_gt hn) hz)
    · have hlt:‖w⁻¹‖<1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ (hK.outside hw)
      exact False.elim (not_lt_of_ge hlt.le hn)
  · intro hz
    exact ⟨Or.inl (Or.inl hz),hK.outside hz⟩

theorem closedSide_eq {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b) :
    GenericReciprocalGeometry.exterior (glued K)=K∪circle := by
  ext z
  constructor
  · rintro ⟨(hz|hz)|⟨w,hw,rfl⟩,hn⟩
    · exact Or.inl hz
    · exact Or.inr hz
    · have hlt:‖w⁻¹‖<1 := by rw [norm_inv];exact inv_lt_one_of_one_lt₀ (hK.outside hw)
      exact False.elim (not_lt_of_ge hn hlt)
  · intro hz
    refine ⟨Or.inl hz,?_⟩
    rcases hz with hz|hz
    · exact (hK.outside hz).le
    · exact hz.ge

/-- The literal finite count for an arbitrary exterior collar set. -/
theorem finite_component_count {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b)
    (hf:(components K).Finite) :
    (components (glued K)).Finite ∧ (components (glued K)).ncard=2*(components K).ncard-1 := by
  have H := GenericReciprocalCorrespondence.finite_component_count (glued_facts hK) hK.radius
    (fun z hl hr => glued_collar hK hl hr)
  rw [openSide_eq hK] at H
  exact H hf

end ArithmeticTopology.GenericReciprocalGluing
#print axioms ArithmeticTopology.GenericReciprocalGluing.glued_facts
#print axioms ArithmeticTopology.GenericReciprocalGluing.glued_collar
#print axioms ArithmeticTopology.GenericReciprocalGluing.openSide_eq
#print axioms ArithmeticTopology.GenericReciprocalGluing.closedSide_eq
#print axioms ArithmeticTopology.GenericReciprocalGluing.finite_component_count
