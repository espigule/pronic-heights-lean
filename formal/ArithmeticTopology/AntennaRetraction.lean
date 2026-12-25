import ArithmeticTopology.GeometricInputs
import ArithmeticTopology.Classification

/-! Actual-core antenna retraction. The only global connectedness input is
connectedness of the full exterior parameter locus, not of an individual IFS. -/
noncomputable section
open Set Classical
namespace ArithmeticTopology.AntennaRetraction
open Classification

def closedExteriorRoots (h : ℤ) : Set ℂ := rootClosure h ∩ {z | 1 ≤ ‖z‖}

def retract (h : ℤ) (a : ℝ) (z : ℂ) : ℂ :=
  if z ∈ closedExteriorCore h then z else if 0 ≤ z.re then (a : ℂ) else (-a : ℂ)

private theorem real_eq (z : ℂ) (hz : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext <;> simp [hz]

/-- A complete signed real trace controls the actual antenna retraction,
without a nonreal regularity or local connectedness hypothesis. -/
theorem continuousOn_retract {h : ℤ} {a : ℝ} (ha : 1 ≤ a)
    (htrace : ∀ x : ℝ, 1 ≤ |x| → ((x : ℂ) ∈ coreClosure h ↔ |x| ≤ a)) :
    ContinuousOn (retract h a) (closedExteriorRoots h) := by
  let C := closedExteriorCore h
  let P : Set ℂ := {z | z.im = 0 ∧ a ≤ z.re}
  let N : Set ℂ := {z | z.im = 0 ∧ z.re ≤ -a}
  have hC : IsClosed C := isClosed_closure.inter (isClosed_le continuous_const continuous_norm)
  have hP : IsClosed P := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le continuous_const Complex.continuous_re)
  have hN : IsClosed N := (isClosed_eq Complex.continuous_im continuous_const).inter
    (isClosed_le Complex.continuous_re continuous_const)
  have hc : ContinuousOn (retract h a) C := by
    apply continuousOn_id.congr
    intro z hz
    exact if_pos hz
  have hp : ContinuousOn (retract h a) P := by
    apply (continuousOn_const : ContinuousOn (fun _ : ℂ => (a : ℂ)) P).congr
    intro z hz
    have hz0 : 0 ≤ z.re := by linarith [hz.2]
    have hn : 1 ≤ |z.re| := by rw [abs_of_nonneg hz0]; linarith [hz.2]
    by_cases hzc : z ∈ closedExteriorCore h
    · have he := (htrace z.re hn).mp ((real_eq z hz.1) ▸ hzc.1)
      rw [abs_of_nonneg hz0] at he
      have heq : z.re = a := le_antisymm he hz.2
      simpa only [retract,if_pos hzc] using (real_eq z hz.1).trans (by simp [heq])
    · simp [retract,hzc,hz0]
  have hn : ContinuousOn (retract h a) N := by
    apply (continuousOn_const : ContinuousOn (fun _ : ℂ => (-a : ℂ)) N).congr
    intro z hz
    have hz0 : z.re < 0 := by linarith [hz.2]
    have hn : 1 ≤ |z.re| := by rw [abs_of_neg hz0]; linarith [hz.2]
    by_cases hzc : z ∈ closedExteriorCore h
    · have he := (htrace z.re hn).mp ((real_eq z hz.1) ▸ hzc.1)
      rw [abs_of_neg hz0] at he
      have heq : z.re = -a := by linarith [hz.2]
      simpa only [retract,if_pos hzc,Complex.ofReal_neg] using (real_eq z hz.1).trans (by simp [heq])
    · simp [retract,hzc,not_le_of_gt hz0]
  have hcont := ContinuousOn.union_isClosed (hC.union hP) hN
    (ContinuousOn.union_isClosed hC hP hc hp) hn
  apply hcont.mono
  intro z hz
  by_cases hc' : z ∈ closedExteriorCore h
  · exact Or.inl (Or.inl hc')
  · have hzreal : z.im = 0 := by
      by_cases hi : z.im = 0
      · exact hi
      · exact (hc' ⟨GeometricInputs.nonreal_rootClosure_mem_core hz.1 hi,hz.2⟩).elim
    have heNorm : ‖z‖ = |z.re| := by
      calc
        ‖z‖ = ‖(z.re : ℂ)‖ := congrArg norm (real_eq z hzreal)
        _ = |z.re| := by simp
    have hnz : 1 ≤ |z.re| := by rw [← heNorm]; exact hz.2
    have ha' : a < |z.re| := by
      apply lt_of_not_ge
      intro hab
      have hm := (htrace z.re hnz).mpr hab
      exact hc' ⟨(real_eq z hzreal).symm ▸ hm,hz.2⟩
    by_cases hsign : 0 ≤ z.re
    · exact Or.inl (Or.inr ⟨hzreal,by simpa [abs_of_nonneg hsign] using ha'.le⟩)
    · exact Or.inr ⟨hzreal,by rw [abs_of_neg (lt_of_not_ge hsign)] at ha'; linarith⟩

/-- The image is the genuine closed exterior core; both attachment points
are supplied by the complete real trace. -/
theorem retract_image {h : ℤ} {a : ℝ} (ha : 1 ≤ a)
    (htrace : ∀ x : ℝ, 1 ≤ |x| → ((x : ℂ) ∈ coreClosure h ↔ |x| ≤ a)) :
    retract h a '' closedExteriorRoots h = closedExteriorCore h := by
  have ha0 : 0 ≤ a := by linarith
  have hpa : (a : ℂ) ∈ closedExteriorCore h := by
    refine ⟨(htrace a (by simpa [abs_of_nonneg ha0] using ha)).mpr ?_,?_⟩
    · simp [abs_of_nonneg ha0]
    · simpa [Real.norm_eq_abs,abs_of_nonneg ha0] using ha
  have hna : (-a : ℂ) ∈ closedExteriorCore h := by
    rw [← Complex.ofReal_neg]
    refine ⟨(htrace (-a) (by simpa [abs_of_nonneg ha0] using ha)).mpr ?_,?_⟩
    · simp [abs_of_nonneg ha0]
    · simpa [Real.norm_eq_abs,abs_of_nonneg ha0] using ha
  apply Subset.antisymm
  · rintro z ⟨w,hw,rfl⟩
    unfold retract
    split_ifs with hc hs
    · exact hc
    · exact hpa
    · exact hna
  · intro z hz
    refine ⟨z,⟨GeometricInputs.core_subset_rootClosure h hz.1,hz.2⟩,?_⟩
    exact if_pos hz

/-- Connectedness of the full exterior parameter locus and one real core
interval imply connectedness of the actual whole-plane nonreal root core. -/
theorem core_connected_of_parameter_locus_and_trace {h : ℤ} (hh : 1 ≤ h)
    {a : ℝ} (ha : 1 ≤ a)
    (htrace : ∀ x : ℝ, 1 ≤ |x| → ((x : ℂ) ∈ coreClosure h ↔ |x| ≤ a))
    (hparams : IsConnected (closedExteriorRoots h)) :
    IsConnected (coreClosure h) := by
  apply core_connected_of_closedExterior_connected hh
  rw [← retract_image ha htrace]
  exact hparams.image _ (continuousOn_retract ha htrace)

end ArithmeticTopology.AntennaRetraction
#print axioms ArithmeticTopology.AntennaRetraction.continuousOn_retract
#print axioms ArithmeticTopology.AntennaRetraction.retract_image
#print axioms ArithmeticTopology.AntennaRetraction.core_connected_of_parameter_locus_and_trace
