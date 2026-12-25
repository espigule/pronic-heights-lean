import ArithmeticTopology.ReciprocalRoots
import Mathlib.Topology.Connected.Basic

/-!
Exact target for the manuscript's main connectedness classification.
This definition states a proof obligation. It is not a theorem or an axiom,
and defining it supplies no evidence that the classification has been proved.
-/
namespace ArithmeticTopology

def MainClassificationStatement : Prop :=
  ∀ h : ℕ, 1 ≤ h →
    (IsConnected (coreClosure (h : ℤ)) ↔
      ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1))

end ArithmeticTopology
