import ArithmeticTopology.HeightSixTrace
import ArithmeticTopology.PronicRealTrace
import ArithmeticTopology.RootSymmetry
import ArithmeticTopology.ParameterConnectedness

/-! The exact real trace and connectedness of the actual height-six core. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixClassification

theorem real_core_iff {x : ℝ} :
    (x:ℂ) ∈ coreClosure 6 ↔ (1:ℝ)/3 ≤ |x| ∧ |x| ≤ 3 := by
  constructor
  · intro hc
    simpa using PronicRealTrace.real_core_abs_bounds (q:=3) (by norm_num) (by simpa using hc)
  · rintro ⟨hl,hr⟩
    have ha := HeightSixTrace.positive_core_interval hl hr
    by_cases hx : 0≤x
    · simpa only [abs_of_nonneg hx] using ha
    · have hn : x<0 := lt_of_not_ge hx
      have he : ((-x:ℝ):ℂ) ∈ coreClosure 6 := by simpa only [abs_of_neg hn] using ha
      simpa using RootSymmetry.core_neg_mem he

theorem core_connected : IsConnected (coreClosure 6) := by
  apply ParameterConnectedness.core_connected_of_real_trace (h:=6) (by norm_num) (a:=3) (by norm_num)
  intro x hx
  norm_num only [Nat.cast_ofNat]
  rw [real_core_iff]
  exact and_iff_right (by linarith)

theorem real_core_trace :
    {x : ℝ | (x:ℂ) ∈ coreClosure 6} = Icc (-3) (-1/3) ∪ Icc (1/3) 3 := by
  ext x
  simp only [mem_setOf_eq,real_core_iff,mem_union,mem_Icc]
  rw [abs_le]
  constructor
  · rintro ⟨hl,hlo,hhi⟩
    rcases le_abs.mp hl with hn | hp
    · exact Or.inr ⟨hn,hhi⟩
    · exact Or.inl ⟨hlo,by linarith⟩
  · rintro (⟨hlo,hhi⟩ | ⟨hlo,hhi⟩)
    · exact ⟨(le_abs.mpr (Or.inr (by linarith))),hlo,by linarith⟩
    · exact ⟨(le_abs.mpr (Or.inl hlo)),by linarith,hhi⟩

end ArithmeticTopology.HeightSixClassification
#print axioms ArithmeticTopology.HeightSixClassification.real_core_iff
#print axioms ArithmeticTopology.HeightSixClassification.core_connected
#print axioms ArithmeticTopology.HeightSixClassification.real_core_trace
