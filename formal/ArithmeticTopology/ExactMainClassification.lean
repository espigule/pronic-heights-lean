import ArithmeticTopology.MainClassification
import ArithmeticTopology.MainContract

/-! Literal target check for the main connectedness classification.

This module checks the actual root-core definition, the positive-height range,
and both directions of the arithmetic equivalence. It does not certify any
other manuscript statement or grant submission approval.
-/
namespace ArithmeticTopology.ReleaseGate

/-- An independent literal type check; no connectedness or separator premises. -/
theorem exact_main_classification :
    ∀ h : _root_.Nat, 1 ≤ h →
      (_root_.IsConnected (_root_.ArithmeticTopology.coreClosure (h : _root_.Int)) ↔
        ∃ q : _root_.Nat, 2 ≤ q ∧ h = q * (q - 1)) :=
  _root_.ArithmeticTopology.Classification.main_classification

/-- Bind the literal theorem to the original, fingerprint-preserved contract. -/
theorem main_contract : _root_.ArithmeticTopology.MainClassificationStatement :=
  _root_.ArithmeticTopology.ReleaseGate.exact_main_classification

end ArithmeticTopology.ReleaseGate
#print axioms ArithmeticTopology.ReleaseGate.exact_main_classification
#print axioms ArithmeticTopology.ReleaseGate.main_contract
