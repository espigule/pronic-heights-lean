import ArithmeticTopology.SmallHeightCoverage
import ArithmeticTopology.UniformVerticalSeparator
import ArithmeticTopology.UniformBoundedSeparators
import ArithmeticTopology.ProperSeparators

/-! The actual separator instance used by the arithmetic classification. -/
noncomputable section
namespace ArithmeticTopology.MainSeparatorInputs
open Classification

theorem small_family (h : ℕ) (hl : 1 ≤ h) (hu : h < 20)
    (hn : ¬ ConnectedHeight (h : ℤ)) : HasCoreSeparator (h : ℤ) := by
  by_cases hs : h < 17
  · exact SmallHeightCoverage.below_seventeen h hl hs hn
  · exact ProperSeparators.fixed_five_separator (by exact_mod_cast (show 17 ≤ h by omega))
      (by exact_mod_cast (show h ≤ 19 by omega))

theorem separator_coverage : SeparatorCoverage :=
  ⟨small_family, UniformVerticalSeparator.vertical_family,
    UniformBoundedSeparators.bounded_family, ProperSeparators.proper_family⟩

theorem nonpronic_not_connected (h : ℕ) (hh : 1 ≤ h)
    (hn : ¬ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) :
    ¬ IsConnected (coreClosure (h : ℤ)) := by
  apply core_separator_not_connected
  apply separator_coverage_all separator_coverage hh
  rwa [connectedHeight_nat_iff]

end ArithmeticTopology.MainSeparatorInputs
#print axioms ArithmeticTopology.MainSeparatorInputs.small_family
#print axioms ArithmeticTopology.MainSeparatorInputs.separator_coverage
#print axioms ArithmeticTopology.MainSeparatorInputs.nonpronic_not_connected
