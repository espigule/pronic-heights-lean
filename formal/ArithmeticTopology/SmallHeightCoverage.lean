import ArithmeticTopology.BinarySeparatorRealization
import ArithmeticTopology.SmallDiskSeparators
import ArithmeticTopology.HeightSevenSeparator
import ArithmeticTopology.HeightTenElevenSeparator
import ArithmeticTopology.SmallFiniteSeparators

/-! Exhaustion of the checked small heights below seventeen. -/
noncomputable section
namespace ArithmeticTopology.SmallHeightCoverage
open Classification

theorem below_seventeen (h : ℕ) (hl : 1 ≤ h) (hu : h < 17)
    (hn : ¬ ConnectedHeight (h : ℤ)) : HasCoreSeparator (h : ℤ) := by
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
  · exact BinarySeparatorRealization.height1_separator
  · exact SmallDiskSeparators.height3_separator
  · exact SmallDiskSeparators.height4_separator
  · exact SmallDiskSeparators.height5_separator
  · exact HeightSevenSeparator.height_seven_separator
  · exact SmallDiskSeparators.height8_separator
  · exact SmallDiskSeparators.height9_separator
  · exact HeightTenElevenSeparator.separator 10 (by norm_num) (by norm_num)
  · exact HeightTenElevenSeparator.separator 11 (by norm_num) (by norm_num)
  · exact SmallFiniteSeparators.s14_separator
  · exact SmallFiniteSeparators.s15_separator
  · exact SmallFiniteSeparators.s16_separator
  · exact SmallFiniteSeparators.s17_separator

end ArithmeticTopology.SmallHeightCoverage
#print axioms ArithmeticTopology.SmallHeightCoverage.below_seventeen
