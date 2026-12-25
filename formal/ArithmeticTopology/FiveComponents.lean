import ArithmeticTopology.RootSymmetry
import ArithmeticTopology.Classification
import ArithmeticTopology.GeometricInputs
import Mathlib.Tactic.FinCases

/-! A right exterior separator gives five distinct actual connected components. -/
noncomputable section
open Set
namespace ArithmeticTopology.FiveComponents

private theorem components_ne_of_map {s u : Set ℂ} (hu : IsOpen u)
    (hf : Disjoint (frontier u) s) {f : ℂ → ℂ} (hc : ContinuousOn f s)
    (hm : Set.MapsTo f s s) {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s)
    (hfa : f a ∈ u) (hfb : f b ∉ u) :
    connectedComponentIn s a ≠ connectedComponentIn s b := by
  intro he
  have hpre := isPreconnected_connectedComponentIn.image f
    (hc.mono (connectedComponentIn_subset s a))
  have hsub : f '' connectedComponentIn s a ⊆ s := by
    rintro _ ⟨w, hw, rfl⟩
    exact hm (connectedComponentIn_subset s a hw)
  have hcsub := hpre.subset_connectedComponentIn
    (mem_image_of_mem f (mem_connectedComponentIn ha)) hsub
  have hub := Classification.component_subset_of_frontier_disjoint hu hf (hm ha) hfa
  apply hfb
  apply hub
  apply hcsub
  exact mem_image_of_mem f (he ▸ mem_connectedComponentIn hb)

theorem five_components_of_right_separator {s u : Set ℂ}
    (hs0 : (0 : ℂ) ∉ s) (hs1 : (1 : ℂ) ∈ s)
    (hsneg : ∀ z ∈ s, -z ∈ s) (hsinv : ∀ z ∈ s, z⁻¹ ∈ s)
    (hu : IsOpen u) (hf : Disjoint (frontier u) s)
    (hur : u ⊆ {z : ℂ | 1 < z.re}) {z : ℂ} (hz : z ∈ s) (hzu : z ∈ u) :
    ∃ p : Fin 5 → ℂ, (∀ i, p i ∈ s) ∧
      Function.Injective (fun i => connectedComponentIn s (p i)) := by
  have hzr : 1 < z.re := hur hzu
  have hzn : 1 < ‖z‖ := lt_of_lt_of_le hzr (Complex.re_le_norm z)
  have hin : ‖z⁻¹‖ < 1 := by
    rw [norm_inv]
    exact (inv_lt_one₀ (by linarith)).mpr hzn
  have hnzu : -z ∉ u := by
    intro hh
    have hh := hur hh
    simp only [Complex.neg_re, mem_setOf_eq] at hh
    linarith
  have hiu : z⁻¹ ∉ u := by
    intro hh
    have hh := hur hh
    exact (not_lt_of_ge (Complex.re_le_norm (z⁻¹))) (hin.trans hh)
  have hniu : -(z⁻¹) ∉ u := by
    intro hh
    have hh := hur hh
    have hh' := Complex.re_le_norm (-(z⁻¹))
    rw [norm_neg] at hh'
    exact (not_lt_of_ge hh') (hin.trans hh)
  have h1u : (1 : ℂ) ∉ u := by
    intro hh
    have hh := hur hh
    simp at hh
  have hn1u : (-1 : ℂ) ∉ u := by
    intro hh
    have hh := hur hh
    norm_num at hh
  have hnz := hsneg z hz
  have hiz := hsinv z hz
  have hniz := hsneg (z⁻¹) hiz
  have hid : ContinuousOn (fun w : ℂ => w) s := continuousOn_id
  have hneg : ContinuousOn (fun w : ℂ => -w) s := continuous_neg.continuousOn
  have hinv : ContinuousOn (fun w : ℂ => w⁻¹) s :=
    continuousOn_id.inv₀ (fun w hw he => hs0 (he ▸ hw))
  have hm_id : Set.MapsTo (fun w : ℂ => w) s s := fun _ hw => hw
  have hm_neg : Set.MapsTo (fun w : ℂ => -w) s s := hsneg
  have hm_inv : Set.MapsTo (fun w : ℂ => w⁻¹) s s := hsinv
  have h01 := components_ne_of_map hu hf hid hm_id hz hnz hzu hnzu
  have h02 := components_ne_of_map hu hf hid hm_id hz hiz hzu hiu
  have h03 := components_ne_of_map hu hf hid hm_id hz hniz hzu hniu
  have h04 := components_ne_of_map hu hf hid hm_id hz hs1 hzu h1u
  have h12 := components_ne_of_map hu hf hneg hm_neg hnz hiz
    (by simpa using hzu) hniu
  have h13 := components_ne_of_map hu hf hneg hm_neg hnz hniz
    (by simpa using hzu) (by simpa using hiu)
  have h14 := components_ne_of_map hu hf hneg hm_neg hnz hs1
    (by simpa using hzu) hn1u
  have h23 := components_ne_of_map hu hf hinv hm_inv hiz hniz
    (by simpa using hzu) (by simpa using hnzu)
  have h24 := components_ne_of_map hu hf hinv hm_inv hiz hs1
    (by simpa using hzu) (by simpa using h1u)
  have h34 := components_ne_of_map hu hf hinv.neg
    (show Set.MapsTo (fun w : ℂ => -(w⁻¹)) s s from fun w hw => hsneg _ (hsinv _ hw))
    hniz hs1 (by simpa using hzu) (by simpa using hn1u)
  let p : Fin 5 → ℂ := ![z, -z, z⁻¹, -(z⁻¹), 1]
  refine ⟨p, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [p] <;> assumption
  · intro i j he
    fin_cases i <;> fin_cases j <;> dsimp [p] at he
    all_goals first | rfl | exact (h01 he).elim | exact (h01 he.symm).elim |
      exact (h02 he).elim | exact (h02 he.symm).elim |
      exact (h03 he).elim | exact (h03 he.symm).elim |
      exact (h04 he).elim | exact (h04 he.symm).elim |
      exact (h12 he).elim | exact (h12 he.symm).elim |
      exact (h13 he).elim | exact (h13 he.symm).elim |
      exact (h14 he).elim | exact (h14 he.symm).elim |
      exact (h23 he).elim | exact (h23 he.symm).elim |
      exact (h24 he).elim | exact (h24 he.symm).elim |
      exact (h34 he).elim | exact (h34 he.symm).elim

theorem actual_core_five_components {h : ℤ} (hh : 1 ≤ h) {u : Set ℂ}
    (hu : IsOpen u) (hf : Disjoint (frontier u) (coreClosure h))
    (hur : u ⊆ {z : ℂ | 1 < z.re}) {z : ℂ}
    (hz : z ∈ coreClosure h) (hzu : z ∈ u) :
    ∃ p : Fin 5 → ℂ, (∀ i, p i ∈ coreClosure h) ∧
      Function.Injective (fun i => connectedComponentIn (coreClosure h) (p i)) := by
  apply five_components_of_right_separator
    (Classification.zero_not_mem_core (by omega))
    (GeometricInputs.unit_circle_subset_coreClosure hh (by simp))
    (fun _ hw => RootSymmetry.core_neg_mem hw)
    (fun w hw => (coreClosure_inv_iff h w).mpr hw) hu hf hur hz hzu

end ArithmeticTopology.FiveComponents
#print axioms ArithmeticTopology.FiveComponents.five_components_of_right_separator
#print axioms ArithmeticTopology.FiveComponents.actual_core_five_components
