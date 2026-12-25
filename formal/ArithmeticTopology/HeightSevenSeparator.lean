import ArithmeticTopology.NormPrefixExclusion
import ArithmeticTopology.UniformVerticalSeparator

/-! A norm-sensitive two-digit separator for the actual height-seven core. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSevenSeparator
open FinitePrefixExclusion SupportCoordinateBounds NormPrefixExclusion

private theorem exit_v {c : ℂ} (hx : c.re=16/5) {s : ℝ × ℝ}
    (hv : (175:ℝ)/121 < |s.2|) : Exit 7 c s := by
  left
  have hn := Complex.re_le_norm c
  rw [hx] at hn
  have hH : (121:ℝ)/25 ≤ (‖c‖-1)^2 := by nlinarith
  have hmul := mul_lt_mul_of_pos_right hv (by norm_num : (0:ℝ)<121/25)
  have hmono := mul_le_mul_of_nonneg_left hH (abs_nonneg s.2)
  norm_num at hmul ⊢
  linarith

private theorem exit_s {c : ℂ} (hx : c.re=16/5) {s : ℝ × ℝ}
    (hs : (1022:ℝ)/121 < |s.1|) : Exit 7 c s := by
  right
  rw [hx]
  norm_num
  linarith

/-- Every legal first two digits give a strict exit on the whole line. -/
theorem line_escape {c : ℂ} (hx : c.re=16/5) :
    Escapes 7 c 2 (2*c.re,1) := by
  right
  intro d
  by_cases hd4 : d.val ≤ 4
  · left
    apply exit_v hx
    have hdr : (d.val:ℝ) ≤ 4 := by exact_mod_cast hd4
    have ha := le_abs_self (2*c.re-(d.val:ℝ))
    dsimp [step]
    rw [hx] at *
    norm_num at *
    linarith
  by_cases hd7 : 7 ≤ d.val
  · left
    apply exit_s hx
    have hdr : (7:ℝ) ≤ d.val := by exact_mod_cast hd7
    have ha := neg_le_abs (2*c.re*(2*c.re-(d.val:ℝ))-(c.re^2+c.im^2))
    dsimp [step]
    rw [hx] at *
    norm_num at *
    nlinarith [sq_nonneg c.im]
  have hd56 : d.val=5 ∨ d.val=6 := by omega
  rcases hd56 with hd5 | hd6
  · by_cases ht : (161:ℝ)/625 ≤ c.im^2
    · left
      left
      have hnorm : ‖c‖^2=(16/5:ℝ)^2+c.im^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply,hx]
        ring
      have hnormlow : (81:ℝ)/25 ≤ ‖c‖ := by nlinarith [norm_nonneg c]
      dsimp [step]
      rw [hx,hd5]
      norm_num
      have hsquare : (3136:ℝ)/625 ≤ (‖c‖-1)^2 := by
        nlinarith [norm_nonneg c]
      rw [abs_of_pos (by norm_num : (0:ℝ) < 7/5)]
      nlinarith
    · right
      intro e
      change Exit 7 c (step c e.val (step c d.val (2*c.re,1)))
      by_cases he : e.val ≤ -3
      · apply exit_v hx
        have her : (e.val:ℝ) ≤ -3 := by exact_mod_cast he
        have ha := le_abs_self (2*c.re*(2*c.re-(d.val:ℝ))-(c.re^2+c.im^2)-(e.val:ℝ))
        dsimp [step]
        rw [hx,hd5] at *
        norm_num at *
        nlinarith
      · apply exit_s hx
        have her : (-2:ℝ) ≤ e.val := by exact_mod_cast (show (-2:ℤ)≤e.val by omega)
        have ha := neg_le_abs
          (2*c.re*(2*c.re*(2*c.re-(d.val:ℝ))-(c.re^2+c.im^2)-(e.val:ℝ))
            -(c.re^2+c.im^2)*(2*c.re-(d.val:ℝ)))
        dsimp [step]
        rw [hx,hd5] at *
        norm_num at *
        nlinarith [sq_nonneg c.im]
  · right
    intro e
    change Exit 7 c (step c e.val (step c d.val (2*c.re,1)))
    apply exit_s hx
    have her : (-7:ℝ) ≤ e.val := by exact_mod_cast e.property.1
    have ha := neg_le_abs
      (2*c.re*(2*c.re*(2*c.re-(d.val:ℝ))-(c.re^2+c.im^2)-(e.val:ℝ))
        -(c.re^2+c.im^2)*(2*c.re-(d.val:ℝ)))
    dsimp [step]
    rw [hx,hd6] at *
    norm_num at *
    nlinarith [sq_nonneg c.im]

/-- The real contact is included by open finite-exit soundness. -/
theorem line_not_mem_core {c : ℂ} (hx : c.re=16/5) : c ∉ coreClosure 7 :=
  escapes_not_mem_core (by norm_num : 1≤(7:ℕ)) (by rw [hx]; norm_num) (line_escape hx)

/-- The explicit nonreal point(7+i√3)/2 lies beyond the excluded line. -/
theorem height_seven_separator : Classification.HasCoreSeparator 7 := by
  let U : Set ℂ := {c | (16:ℝ)/5<c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : Disjoint (frontier U) (coreClosure 7) := by
    apply Set.disjoint_left.mpr
    intro c hc
    have he := frontier_lt_subset_eq continuous_const Complex.continuous_re hc
    exact line_not_mem_core he.symm
  refine ⟨U,hU,hf,UniformVerticalSeparator.eta 3,1,?_,?_,?_,?_⟩
  · exact UniformVerticalSeparator.eta_mem_core (h:=7) (q:=3) (by norm_num) (by norm_num)
  · norm_num [U,UniformVerticalSeparator.eta]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)
  · norm_num [U]

end ArithmeticTopology.HeightSevenSeparator
#print axioms ArithmeticTopology.HeightSevenSeparator.line_escape
#print axioms ArithmeticTopology.HeightSevenSeparator.line_not_mem_core
#print axioms ArithmeticTopology.HeightSevenSeparator.height_seven_separator
