import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-! Elementary soundness lemmas for moving interval covers.
All bounds refer to actual real endpoints. No certificate, word, or
geometric coverage assertion is assumed in place of those inequalities. -/

namespace ArithmeticTopology.IntervalChains

/-- An affine inequality holding at both endpoints holds throughout the
closed interval, including the degenerate interval. -/
theorem affine_le_on_interval {a b c d l r u : ℝ}
    (hlu : l ≤ u) (hur : u ≤ r)
    (hl : a * l + b ≤ c * l + d) (hr : a * r + b ≤ c * r + d) :
    a * u + b ≤ c * u + d := by
  by_cases hac : a ≤ c
  · nlinarith [mul_nonneg (sub_nonneg.mpr hlu) (sub_nonneg.mpr hac)]
  · have hca : c ≤ a := le_of_lt (lt_of_not_ge hac)
    nlinarith [mul_nonneg (sub_nonneg.mpr hur) (sub_nonneg.mpr hca)]

/-- A single interval whose endpoints bracket [0,H] covers that interval. -/
theorem interval_cover_one {l r H w : ℝ}
    (hstart : l ≤ 0) (hend : H ≤ r) (hw0 : 0 ≤ w) (hwH : w ≤ H) :
    l ≤ w ∧ w ≤ r :=
  ⟨hstart.trans hw0, hwH.trans hend⟩

/-- Two overlapping intervals cover [0,H] when their extreme endpoints do.
The individual endpoints need not be separately ordered. -/
theorem interval_cover_two {l₁ r₁ l₂ r₂ H w : ℝ}
    (hstart : l₁ ≤ 0) (hlink : l₂ ≤ r₁) (hend : H ≤ r₂)
    (hw0 : 0 ≤ w) (hwH : w ≤ H) :
    (l₁ ≤ w ∧ w ≤ r₁) ∨ (l₂ ≤ w ∧ w ≤ r₂) := by
  by_cases hw : w ≤ r₁
  · exact Or.inl ⟨hstart.trans hw0, hw⟩
  · exact Or.inr ⟨hlink.trans (le_of_lt (lt_of_not_ge hw)), hwH.trans hend⟩

/-- Three consecutively overlapping intervals cover [0,H]. -/
theorem interval_cover_three {l₁ r₁ l₂ r₂ l₃ r₃ H w : ℝ}
    (hstart : l₁ ≤ 0) (hlink₁ : l₂ ≤ r₁) (hlink₂ : l₃ ≤ r₂)
    (hend : H ≤ r₃) (hw0 : 0 ≤ w) (hwH : w ≤ H) :
    (l₁ ≤ w ∧ w ≤ r₁) ∨ (l₂ ≤ w ∧ w ≤ r₂) ∨ (l₃ ≤ w ∧ w ≤ r₃) := by
  by_cases hw₁ : w ≤ r₁
  · exact Or.inl ⟨hstart.trans hw0, hw₁⟩
  · by_cases hw₂ : w ≤ r₂
    · exact Or.inr (Or.inl ⟨hlink₁.trans (le_of_lt (lt_of_not_ge hw₁)), hw₂⟩)
    · exact Or.inr (Or.inr ⟨hlink₂.trans (le_of_lt (lt_of_not_ge hw₂)), hwH.trans hend⟩)

/-- Any point between the first and last of a nontrivial finite cut list
belongs to some consecutive closed strip. Monotonicity is unnecessary. -/
theorem consecutive_cut_cover {n : ℕ} (hn : 0 < n)
    (cuts : Fin (n + 1) → ℝ) (u : ℝ)
    (hfirst : cuts 0 ≤ u) (hlast : u ≤ cuts (Fin.last n)) :
    ∃ i : Fin n, cuts i.castSucc ≤ u ∧ u ≤ cuts i.succ := by
  by_contra hnone
  push_neg at hnone
  have hle : ∀ j : Fin (n + 1), cuts j ≤ u := by
    intro j
    induction j using Fin.induction with
    | zero => exact hfirst
    | succ i hi => exact (hnone i hi).le
  let i : Fin n := ⟨n - 1, by omega⟩
  have hi : i.succ = Fin.last n := by
    apply Fin.ext
    dsimp [i]
    omega
  have hlt := hnone i (hle i.castSucc)
  rw [hi] at hlt
  exact (not_lt_of_ge hlast) hlt

end ArithmeticTopology.IntervalChains

#print axioms ArithmeticTopology.IntervalChains.affine_le_on_interval
#print axioms ArithmeticTopology.IntervalChains.interval_cover_one
#print axioms ArithmeticTopology.IntervalChains.interval_cover_two
#print axioms ArithmeticTopology.IntervalChains.interval_cover_three
#print axioms ArithmeticTopology.IntervalChains.consecutive_cut_cover
