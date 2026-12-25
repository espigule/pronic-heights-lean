import ArithmeticTopology.MainSeparatorInputs
import ArithmeticTopology.HeightTwoClassification
import ArithmeticTopology.HeightSixClassification
import ArithmeticTopology.PronicClassification
import ArithmeticTopology.MainContract

/-! The main arithmetic classification assembled solely from actual-set theorems. -/
noncomputable section
namespace ArithmeticTopology.Classification

theorem actual_positive_inputs : ConnectedExteriorInputs := by
  refine ⟨?_, ?_, ?_⟩
  · exact (core_connected_iff_closedExterior_connected (by norm_num : (1 : ℤ) ≤ 2)).mp
      HeightTwoClassification.core_connected
  · exact (core_connected_iff_closedExterior_connected (by norm_num : (1 : ℤ) ≤ 6)).mp
      HeightSixClassification.core_connected
  · intro q hq
    have hqz : (4 : ℤ) ≤ q := by exact_mod_cast hq
    apply (core_connected_iff_closedExterior_connected (by nlinarith :
      (1 : ℤ) ≤ (q : ℤ) * ((q : ℤ) - 1))).mp
    exact PronicClassification.core_connected hq

theorem main_classification :
    ∀ h : ℕ, 1 ≤ h → (IsConnected (coreClosure (h : ℤ)) ↔
      ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) :=
  conditional_classification_assembly actual_positive_inputs
    MainSeparatorInputs.separator_coverage

end ArithmeticTopology.Classification
#print axioms ArithmeticTopology.Classification.actual_positive_inputs
#print axioms ArithmeticTopology.Classification.main_classification
