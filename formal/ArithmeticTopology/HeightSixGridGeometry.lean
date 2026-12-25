import ArithmeticTopology.HeightSixBufferedControl

/-! Real geometry behind a compressed integer grid certificate.  The lemmas
bound the whole closed source rectangles and their closed buffers, including
all parameter and grid boundaries. -/
noncomputable section
namespace ArithmeticTopology.HeightSixGridGeometry

/-- Consecutive unit columns cover their entire closed horizontal interval. -/
theorem unit_columns_cover (m : ℕ) {b t : ℝ}
    (hl : b ≤ t) (hr : t ≤ b + (m : ℝ) + 1) :
    ∃ i : ℕ, i ≤ m ∧ b + (i : ℝ) ≤ t ∧ t ≤ b + (i : ℝ) + 1 := by
  induction m generalizing b with
  | zero => exact ⟨0, le_rfl, by simpa using hl, by simpa using hr⟩
  | succ m ih =>
    by_cases h : t ≤ b + 1
    · exact ⟨0, by omega, by simpa using hl, by simpa using h⟩
    · obtain ⟨i, hi, hiL, hiR⟩ := ih (b := b + 1) (by linarith) (by
        push_cast at hr ⊢
        linarith)
      refine ⟨i + 1, by omega, ?_, ?_⟩ <;> push_cast <;> linarith

/-- A bilinear lower bound needs just the two parameter endpoints when
multiplication by the parameter preserves the source order. -/
theorem corner_lower {a b x p l L : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hx : 0 ≤ x) (hp : l ≤ p) (hLa : L ≤ a * l) (hLb : L ≤ b * l) :
    L ≤ x * p := by
  have hxp : x * l ≤ x * p := mul_le_mul_of_nonneg_left hp hx
  by_cases hl : 0 ≤ l
  · exact hLa.trans ((mul_le_mul_of_nonneg_right ha hl).trans hxp)
  · exact hLb.trans ((mul_le_mul_of_nonpos_right hb (le_of_not_ge hl)).trans hxp)

/-- The corresponding bilinear upper bound at both parameter endpoints. -/
theorem corner_upper {a b x p u U : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (hx : 0 ≤ x) (hp : p ≤ u) (hUa : a * u ≤ U) (hUb : b * u ≤ U) :
    x * p ≤ U := by
  have hxp : x * p ≤ x * u := mul_le_mul_of_nonneg_left hp hx
  by_cases hu : 0 ≤ u
  · exact hxp.trans ((mul_le_mul_of_nonneg_right hb hu).trans hUb)
  · exact hxp.trans ((mul_le_mul_of_nonpos_right ha (le_of_not_ge hu)).trans hUa)

/-- Four integer endpoint inequalities, after scaling by the positive grid
denominators, enclose a complete closed buffered real jet image. -/
theorem buffered_image_box {a b x i l u d m P V : ℝ}
    (ha : a ≤ x) (hb : x ≤ b) (hx : 0 ≤ x)
    (hP : i ≤ P ∧ P ≤ i + 1) (hV : l ≤ V ∧ V ≤ u + 1)
    {p v PL PH VL VH : ℝ}
    (hp : |p - (x * P - d)| ≤ m) (hv : |v - (x * (P + V) - d)| ≤ m)
    (hPL : PL ≤ a * i - d - m ∧ PL ≤ b * i - d - m)
    (hPH : a * (i + 1) - d + m ≤ PH ∧ b * (i + 1) - d + m ≤ PH)
    (hVL : VL ≤ a * (i + l) - d - m ∧ VL ≤ b * (i + l) - d - m)
    (hVH : a * (i + u + 2) - d + m ≤ VH ∧ b * (i + u + 2) - d + m ≤ VH) :
    PL ≤ p ∧ p ≤ PH ∧ VL ≤ v ∧ v ≤ VH := by
  have h1 := corner_lower ha hb hx hP.1 (show PL + d + m ≤ a * i by linarith)
    (show PL + d + m ≤ b * i by linarith)
  have h2 := corner_upper ha hb hx hP.2 (show a * (i + 1) ≤ PH + d - m by linarith)
    (show b * (i + 1) ≤ PH + d - m by linarith)
  have h3 := corner_lower ha hb hx (show i + l ≤ P + V by linarith)
    (show VL + d + m ≤ a * (i + l) by linarith)
    (show VL + d + m ≤ b * (i + l) by linarith)
  have h4 := corner_upper ha hb hx (show P + V ≤ i + u + 2 by linarith)
    (show a * (i + u + 2) ≤ VH + d - m by linarith)
    (show b * (i + u + 2) ≤ VH + d - m by linarith)
  rcases abs_le.mp hp with ⟨hpL, hpR⟩
  rcases abs_le.mp hv with ⟨hvL, hvR⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Verified target rows for consecutive columns cover a whole image box.
The target-row membership premise will be discharged by the compressed row
partition; it is not inferred from the arithmetic bounds alone. -/
theorem target_rows_cover (m : ℕ) (b : ℝ) (K : Set (ℝ × ℝ))
    (lo hi : ℕ → ℝ) {p v VL VH : ℝ}
    (hp : b ≤ p ∧ p ≤ b + (m : ℝ) + 1) (hv : VL ≤ v ∧ v ≤ VH)
    (hvertical : ∀ i ≤ m, lo i ≤ VL ∧ VH ≤ hi i)
    (hrows : ∀ i ≤ m, ∀ q w : ℝ,
      b + (i : ℝ) ≤ q → q ≤ b + (i : ℝ) + 1 → lo i ≤ w → w ≤ hi i → (q, w) ∈ K) :
    (p, v) ∈ K := by
  obtain ⟨i, hiM, hiL, hiR⟩ := unit_columns_cover m hp.1 hp.2
  exact hrows i hiM p v hiL hiR ((hvertical i hiM).1.trans hv.1)
    (hv.2.trans (hvertical i hiM).2)

end ArithmeticTopology.HeightSixGridGeometry
#print axioms ArithmeticTopology.HeightSixGridGeometry.unit_columns_cover
#print axioms ArithmeticTopology.HeightSixGridGeometry.corner_lower
#print axioms ArithmeticTopology.HeightSixGridGeometry.corner_upper
#print axioms ArithmeticTopology.HeightSixGridGeometry.buffered_image_box
#print axioms ArithmeticTopology.HeightSixGridGeometry.target_rows_cover
