import ArithmeticTopology.PronicLowOuterThresholds

/-! Exact capture margins for the limiting outer traces. -/
noncomputable section
namespace ArithmeticTopology.PronicLowLimitCapture
open PronicOuterThresholds (tau0 sigma0)
open PronicLowOuterThresholds

private theorem margin_bounds {q : ℝ} (hq : 4≤q) (hq7 : q≤7) :
    1/2≤tau0 q-1/220 ∧ tau0 q-1/220<1 ∧
    q-1≤sigma0 q-1/220 := by
  have hq0 : 0<q := by linarith
  have h2 : 2/q≤1/2 := (div_le_iff₀ hq0).mpr (by linarith)
  have hsmall : 1/(2*q^2)≥1/98 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have htp : 1/(2*q^2)≤1/q :=
    (div_le_div_iff₀ (by positivity) hq0).mpr (by nlinarith)
  have hi : 0<1/q := by positivity
  have hsig : 1/(2*q)≥1/14 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨?_,?_,?_⟩
  · unfold tau0
    linarith
  · unfold tau0
    have htwo : 2/q=2*(1/q) := by ring
    rw [htwo]
    linarith
  · unfold sigma0
    linarith

/-- Every left limiting capture interval has both prescribed margins and
lies in the physical layer range 0<z<q. -/
theorem left_capture {q z : ℝ} (hq : 4≤q) (hq7 : q≤7) (hl : Wlo q≤z) (hr : z≤Whi q) :
    0<z ∧ z<q ∧
    |(z-1)/(q-1)|≤tau0 q-1/220 ∧
    |(z-((q-1)^2+1))/(q-1)|≤sigma0 q-1/220 := by
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  obtain ⟨hRlo,hRhi,hSlo⟩ := margin_bounds hq hq7
  have hS0 : 0≤sigma0 q-1/220 := by linarith
  have hz0 : 0<z := lt_of_lt_of_le (outer_lower_positive hq).1 hl
  have hWhi : Whi q=1+(q-1)*(tau0 q-1/220) := by unfold Whi; ring
  have hWlo : Wlo q=(q-1)^2+1-(q-1)*(sigma0 q-1/220) := by
    unfold Wlo sigma0
    field_simp
    ring
  have hzq : z<q := by
    rw [hWhi] at hr
    have he := mul_lt_mul_of_pos_left hRhi ha
    nlinarith
  have hRa : 1≤(q-1)*(tau0 q-1/220) := by
    have he := mul_le_mul_of_nonneg_left hRlo ha.le
    nlinarith
  refine ⟨hz0,hzq,?_,?_⟩
  · apply abs_le.mpr
    constructor
    · apply (le_div_iff₀ ha).mpr
      nlinarith
    · apply (div_le_iff₀ ha).mpr
      rw [hWhi] at hr
      nlinarith
  · apply abs_le.mpr
    constructor
    · apply (le_div_iff₀ ha).mpr
      rw [hWlo] at hl
      nlinarith
    · apply (div_le_iff₀ ha).mpr
      have hpos := mul_nonneg hS0 ha.le
      nlinarith [sq_nonneg (q-2)]

/-- Every right limiting capture interval has both prescribed margins and
lies in the physical layer range 0<z<2q. -/
theorem right_capture {q z : ℝ} (hq : 4≤q) (hq7 : q≤7) (hl : Ulo q≤z) (hr : z≤Uhi q) :
    0<z ∧ z<2*q ∧
    |(q-2-z)/(q-1)|≤tau0 q-1/220 ∧
    |((q-2)^2+z)/(q-1)|≤sigma0 q-1/220 := by
  have ha : 0<q-1 := by linarith
  obtain ⟨hRlo,hRhi,hSlo⟩ := margin_bounds hq hq7
  have hS0 : 0≤sigma0 q-1/220 := by linarith
  have hz0 : 0<z := lt_of_lt_of_le (outer_lower_positive hq).2 hl
  have hUlo : Ulo q=q-2-(q-1)*(tau0 q-1/220) := by unfold Ulo; ring
  have hUhi : Uhi q=q-2+(q-1)*(tau0 q-1/220) := by unfold Uhi; ring
  rw [hUlo] at hl
  rw [hUhi] at hr
  have hRmul := mul_lt_mul_of_pos_left hRhi ha
  have hSmul := mul_le_mul_of_nonneg_right hSlo ha.le
  refine ⟨hz0,by nlinarith,?_,?_⟩
  · apply abs_le.mpr
    constructor
    · apply (le_div_iff₀ ha).mpr
      nlinarith
    · apply (div_le_iff₀ ha).mpr
      nlinarith
  · rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ ha).mpr
    nlinarith

end ArithmeticTopology.PronicLowLimitCapture
#print axioms ArithmeticTopology.PronicLowLimitCapture.left_capture
#print axioms ArithmeticTopology.PronicLowLimitCapture.right_capture
