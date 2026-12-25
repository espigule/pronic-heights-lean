import ArithmeticTopology.Annulus
import ArithmeticTopology.Classification
import ArithmeticTopology.GeometricInputs
import ArithmeticTopology.FullRootLocalConnectedness

noncomputable section
open Set

namespace ArithmeticTopology.FrameworkRootDictionary

/-- Localization of closure to the open exterior of the unit disk. -/
theorem exterior_closure_localization (S : Set ℂ) {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ closure (S ∩ {w : ℂ | 1 < ‖w‖}) ↔ z ∈ closure S := by
  constructor
  · intro hs
    exact closure_mono (show S ∩ {w : ℂ | 1 < ‖w‖} ⊆ S from inter_subset_left) hs
  · intro hs
    have ho : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    exact ho.closure_inter ⟨hs, hz⟩

/-- Literal exterior monic-root approximation, restricted to the same exterior. -/
theorem exterior_monic_series {h : ℤ} (hh : 1 ≤ h) {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ closure (MonicApproximation.monicRootSet h ∩ {w : ℂ | 1 < ‖w‖}) ↔
      ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
        HasSum (fun n => (d n : ℂ) * z⁻¹ ^ (n + 1)) 1 := by
  rw [exterior_closure_localization _ hz]
  exact MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits hh hz

/-- A non-real exterior monic limit is approached by non-real exterior monic roots. -/
theorem nonreal_exterior_monic_approximation {h : ℤ} {z : ℂ}
    (hz : z ∈ MonicApproximation.monicRootClosure h) (hout : 1 < ‖z‖)
    (him : z.im ≠ 0) :
    z ∈ closure {w : ℂ | w ∈ MonicApproximation.monicRootSet h ∧
      w.im ≠ 0 ∧ 1 < ‖w‖} := by
  have ho : IsOpen {w : ℂ | w.im ≠ 0 ∧ 1 < ‖w‖} :=
    (isOpen_ne.preimage Complex.continuous_im).inter
      (isOpen_lt continuous_const continuous_norm)
  exact ho.closure_inter ⟨hz, him, hout⟩

/-- Exterior core points are precisely relative limits of non-real exterior root limits. -/
theorem exterior_core_nonreal_closure {h : ℤ} {z : ℂ} (hout : 1 < ‖z‖) :
    z ∈ coreClosure h ↔
      z ∈ closure {w : ℂ | w ∈ rootClosure h ∧ w.im ≠ 0 ∧ 1 < ‖w‖} := by
  constructor
  · intro hc
    have hl := (exterior_closure_localization (nonrealRootSet h) hout).mpr hc
    apply closure_mono _ hl
    intro w hw
    exact ⟨subset_closure hw.1.1, hw.1.2, hw.2⟩
  · intro hc
    have hs : {w : ℂ | w ∈ rootClosure h ∧ w.im ≠ 0 ∧ 1 < ‖w‖} ⊆
        coreClosure h := fun _ hw => GeometricInputs.nonreal_rootClosure_mem_core hw.1 hw.2.1
    exact (closure_minimal hs isClosed_closure) hc

/-- The open-exterior/circle/inverse decomposition of any reciprocal set away from zero. -/
theorem reciprocal_open_decomposition (S : Set ℂ)
    (hinv : ∀ z : ℂ, z⁻¹ ∈ S ↔ z ∈ S)
    (hcircle : {z : ℂ | ‖z‖ = 1} ⊆ S) :
    S \ {0} = (S ∩ {z : ℂ | 1 < ‖z‖}) ∪ {z : ℂ | ‖z‖ = 1} ∪
      (fun z : ℂ => z⁻¹) '' (S ∩ {z : ℂ | 1 < ‖z‖}) := by
  ext z
  constructor
  · rintro ⟨hz, hz0⟩
    have hzero : z ≠ 0 := by simpa using hz0
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · right
      refine ⟨z⁻¹, ⟨(hinv z).mpr hz, ?_⟩, inv_inv z⟩
      change 1 < ‖z⁻¹‖
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hzero)).mpr hlt
    · exact Or.inl (Or.inr heq)
    · exact Or.inl (Or.inl ⟨hz, hgt⟩)
  · intro hz
    rcases hz with ((hz | hz) | hz)
    · exact ⟨hz.1, by simpa using (norm_pos_iff.mp (lt_trans (by norm_num) hz.2))⟩
    · refine ⟨hcircle hz, ?_⟩
      change z ≠ 0
      intro he
      change ‖z‖ = 1 at hz
      simp [he] at hz
    · rcases hz with ⟨w, ⟨hw, hout⟩, rfl⟩
      exact ⟨(hinv w).mpr hw, by
        simpa using inv_ne_zero (norm_pos_iff.mp (lt_trans (by norm_num) hout))⟩

/-- Literal decomposition of the actual core using the open exterior. -/
theorem core_open_decomposition {h : ℤ} (hh : 1 ≤ h) :
    coreClosure h = (coreClosure h ∩ {z : ℂ | 1 < ‖z‖}) ∪
      {z : ℂ | ‖z‖ = 1} ∪
      (fun z : ℂ => z⁻¹) '' (coreClosure h ∩ {z : ℂ | 1 < ‖z‖}) := by
  have he := reciprocal_open_decomposition (coreClosure h) (coreClosure_inv_iff h)
    (fun _ hz => GeometricInputs.unit_circle_subset_coreClosure hh hz)
  have hdiff : coreClosure h \ {0} = coreClosure h := by
    ext z
    simp only [mem_diff, mem_singleton_iff, and_iff_left_iff_imp]
    intro hz he
    exact Classification.zero_not_mem_core (by omega) (he ▸ hz)
  rwa [hdiff] at he

/-- Literal decomposition of the actual root closure using the open exterior. -/
theorem root_open_decomposition {h : ℤ} (hh : 1 ≤ h) :
    rootClosure h = {0} ∪ (rootClosure h ∩ {z : ℂ | 1 < ‖z‖}) ∪
      {z : ℂ | ‖z‖ = 1} ∪
      (fun z : ℂ => z⁻¹) '' (rootClosure h ∩ {z : ℂ | 1 < ‖z‖}) := by
  have he := reciprocal_open_decomposition (rootClosure h) (rootClosure_inv_iff h)
    (fun _ hz => GeometricInputs.unit_circle_subset_rootClosure hh hz)
  have hzero := FullRootLocalConnectedness.zero_mem_rootClosure hh
  ext z
  constructor
  · intro hz
    by_cases hz0 : z = 0
    · exact Or.inl (Or.inl (Or.inl hz0))
    · have hm : z ∈ rootClosure h \ {0} := ⟨hz, hz0⟩
      rw [he] at hm
      rcases hm with ((hm | hm) | hm)
      · exact Or.inl (Or.inl (Or.inr hm))
      · exact Or.inl (Or.inr hm)
      · exact Or.inr hm
  · intro hz
    rcases hz with (((hz | hz) | hz) | hz)
    · simpa [show z = 0 from hz] using hzero
    · exact hz.1
    · exact GeometricInputs.unit_circle_subset_rootClosure hh hz
    · rcases hz with ⟨w, hw, rfl⟩
      exact (rootClosure_inv_iff h w).mpr hw.1

end ArithmeticTopology.FrameworkRootDictionary

#print axioms ArithmeticTopology.FrameworkRootDictionary.exterior_closure_localization
#print axioms ArithmeticTopology.FrameworkRootDictionary.exterior_monic_series
#print axioms ArithmeticTopology.FrameworkRootDictionary.nonreal_exterior_monic_approximation
#print axioms ArithmeticTopology.FrameworkRootDictionary.exterior_core_nonreal_closure
#print axioms ArithmeticTopology.FrameworkRootDictionary.reciprocal_open_decomposition
#print axioms ArithmeticTopology.FrameworkRootDictionary.core_open_decomposition
#print axioms ArithmeticTopology.FrameworkRootDictionary.root_open_decomposition
