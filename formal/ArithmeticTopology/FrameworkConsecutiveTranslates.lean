import ArithmeticTopology.ConsecutiveTranslates

noncomputable section
open Set

namespace ArithmeticTopology.FrameworkConsecutiveTranslates

/-- The literal family form: one overlap at distinct indices forces every
consecutive overlap in the translated continuum family. -/
theorem all_consecutive_overlap {K : Set ℂ} (hKc : IsCompact K)
    (hK : IsConnected K) {j k : ℕ} (hjk : j < k)
    (hov : ((fun w : ℂ => 2 * (j : ℂ) + w) '' K ∩
      (fun w : ℂ => 2 * (k : ℂ) + w) '' K).Nonempty) :
    ∀ l : ℕ, ((fun w : ℂ => 2 * (l : ℂ) + w) '' K ∩
      (fun w : ℂ => 2 * ((l + 1 : ℕ) : ℂ) + w) '' K).Nonempty := by
  obtain ⟨z, ⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩ := hov
  have hcast : ((k - j : ℕ) : ℂ) = (k : ℂ) - (j : ℂ) := Nat.cast_sub (Nat.le_of_lt hjk)
  have hbase : (K ∩ (fun w : ℂ => w + 2 * ((k - j : ℕ) : ℂ)) '' K).Nonempty := by
    refine ⟨a, ha, b, hb, ?_⟩
    rw [hcast]
    linear_combination hbz - haz
  obtain ⟨a, ha, b, hb, hba⟩ :=
    ConsecutiveTranslates.complex_adjacent_translate_overlap hKc hK
      (show 1 ≤ k - j by omega) hbase
  intro l
  refine ⟨2 * (l : ℂ) + a, ⟨a, ha, rfl⟩, b, hb, ?_⟩
  push_cast
  linear_combination hba

end ArithmeticTopology.FrameworkConsecutiveTranslates

#print axioms ArithmeticTopology.FrameworkConsecutiveTranslates.all_consecutive_overlap
