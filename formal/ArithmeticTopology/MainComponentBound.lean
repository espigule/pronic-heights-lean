import ArithmeticTopology.SmallRightCoverage
import ArithmeticTopology.UniformBoundedRightSeparators

/-! Every nonpronic height has five distinct actual core components. -/
noncomputable section
namespace ArithmeticTopology.MainComponentBound
open Classification

theorem right_separator (h : ℕ) (hh : 1 ≤ h)
    (hn : ¬ ConnectedHeight (h : ℤ)) : RightCoreSeparator.HasRightSeparator (h : ℤ) := by
  by_cases hsmall : h < 20
  · exact SmallRightCoverage.small_family h hh hsmall hn
  · obtain ⟨q, ⟨hq, hl, hu⟩, _⟩ := exists_unique_large_pronic_gap (by omega) hn
    have hqz : (5 : ℤ) ≤ q := by exact_mod_cast hq
    have hlz : (q : ℤ) * ((q : ℤ) - 1) < (h : ℤ) := by
      have hcast : ((q * (q - 1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q)]
        norm_num
      rw [← hcast]
      exact_mod_cast hl
    have huz : (h : ℤ) < (q : ℤ) * ((q : ℤ) + 1) := by exact_mod_cast hu
    rcases separator_ranges_exhaust_gap hlz huz with hr | hr | hr
    · exact VerticalRightSeparators.vertical_family h q hqz hr.1 hr.2
    · exact UniformBoundedRightSeparators.bounded_family h q hqz hr.1 hr.2
    · exact ProperRightSeparators.proper_family h q hqz hr.1 hr.2

theorem nonpronic_five_components (h : ℕ) (hh : 1 ≤ h)
    (hn : ¬ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) :
    ∃ p : Fin 5 → ℂ, (∀ i, p i ∈ coreClosure (h : ℤ)) ∧
      Function.Injective (fun i => connectedComponentIn (coreClosure (h : ℤ)) (p i)) := by
  apply RightCoreSeparator.five_components (by exact_mod_cast hh)
  apply right_separator h hh
  rwa [connectedHeight_nat_iff]

end ArithmeticTopology.MainComponentBound
#print axioms ArithmeticTopology.MainComponentBound.right_separator
#print axioms ArithmeticTopology.MainComponentBound.nonpronic_five_components
