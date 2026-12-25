import ArithmeticTopology.ProperRightSeparators
import ArithmeticTopology.BinaryRightSeparator
import ArithmeticTopology.SmallDiskRightSeparators
import ArithmeticTopology.VerticalRightSeparators
import ArithmeticTopology.HeightTenElevenRightSeparator
import ArithmeticTopology.SmallFiniteRightSeparators

/-! Exhaustion of the checked small heights below seventeen. -/
noncomputable section
namespace ArithmeticTopology.SmallRightCoverage
open Classification

theorem below_seventeen (h : ℕ) (hl : 1 ≤ h) (hu : h < 17)
    (hn : ¬ ConnectedHeight (h : ℤ)) : RightCoreSeparator.HasRightSeparator (h : ℤ) := by
  have h2 : h ≠ 2 := by
    intro he
    apply hn
    exact ⟨2, by norm_num, by simp [he]⟩
  have h6 : h ≠ 6 := by
    intro he
    apply hn
    exact ⟨3, by norm_num, by simp [he]⟩
  have h12 : h ≠ 12 := by
    intro he
    apply hn
    exact ⟨4, by norm_num, by simp [he]⟩
  have he : h = 1 ∨ h = 3 ∨ h = 4 ∨ h = 5 ∨ h = 7 ∨ h = 8 ∨ h = 9 ∨
      h = 10 ∨ h = 11 ∨ h = 13 ∨ h = 14 ∨ h = 15 ∨ h = 16 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact BinaryRightSeparator.height_one
  · exact SmallDiskRightSeparators.height3_separator
  · exact SmallDiskRightSeparators.height4_separator
  · exact SmallDiskRightSeparators.height5_separator
  · exact VerticalRightSeparators.height_seven
  · exact SmallDiskRightSeparators.height8_separator
  · exact SmallDiskRightSeparators.height9_separator
  · exact HeightTenElevenRightSeparator.separator 10 (by norm_num) (by norm_num)
  · exact HeightTenElevenRightSeparator.separator 11 (by norm_num) (by norm_num)
  · exact SmallFiniteRightSeparators.s14_separator
  · exact SmallFiniteRightSeparators.s15_separator
  · exact SmallFiniteRightSeparators.s16_separator
  · exact SmallFiniteRightSeparators.s17_separator


theorem small_family (h : ℕ) (hl : 1 ≤ h) (hu : h < 20)
    (hn : ¬ ConnectedHeight (h : ℤ)) : RightCoreSeparator.HasRightSeparator (h : ℤ) := by
  by_cases hs : h < 17
  · exact below_seventeen h hl hs hn
  · exact ProperRightSeparators.fixed_five_separator
      (by exact_mod_cast (show 17 ≤ h by omega))
      (by exact_mod_cast (show h ≤ 19 by omega))

end ArithmeticTopology.SmallRightCoverage
#print axioms ArithmeticTopology.SmallRightCoverage.below_seventeen

#print axioms ArithmeticTopology.SmallRightCoverage.small_family
