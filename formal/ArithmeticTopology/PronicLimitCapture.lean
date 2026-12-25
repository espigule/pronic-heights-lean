import ArithmeticTopology.PronicOuterThresholds

/-! Exact capture margins for the limiting outer traces. -/
noncomputable section
namespace ArithmeticTopology.PronicLimitCapture
open PronicOuterThresholds

private theorem margin_bounds {q : ℝ} (hq : 8≤q) :
    1/2≤tau0 q-1/(5*q) ∧ tau0 q-1/(5*q)<1 ∧
    q-1≤sigma0 q-1/(5*q) := by
  have hq0 : 0<q := by linarith
  have hq2 : 0<q^2 := sq_pos_of_pos hq0
  have h2 : 2/q≤1/4 := (div_le_iff₀ hq0).mpr (by linarith)
  have h5 : 1/(5*q)≤1/40 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have ht : 0≤1/(2*q^2) := by positivity
  have htp : 1/(2*q^2)≤1/q :=
    (div_le_div_iff₀ (by positivity) hq0).mpr (by nlinarith)
  have hi : 0<1/q := by positivity
  have he : 0<1/(5*q) := by positivity
  have hs : sigma0 q-1/(5*q)=q-1+3/(10*q) := by unfold sigma0; ring
  refine ⟨?_,?_,?_⟩
  · unfold tau0
    linarith
  · unfold tau0
    have htwo : 2/q=2*(1/q) := by ring
    rw [htwo]
    linarith
  · rw [hs]
    linarith [show 0≤3/(10*q) by positivity]

/-- Every left limiting capture interval has both prescribed margins and
lies in the physical layer range 0<z<q. -/
theorem left_capture {q z : ℝ} (hq : 8≤q) (hl : Wlo q≤z) (hr : z≤Whi q) :
    0<z ∧ z<q ∧
    |(z-1)/(q-1)|≤tau0 q-1/(5*q) ∧
    |(z-((q-1)^2+1))/(q-1)|≤sigma0 q-1/(5*q) := by
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  obtain ⟨hRlo,hRhi,hSlo⟩ := margin_bounds hq
  have hS0 : 0≤sigma0 q-1/(5*q) := by linarith
  have hz0 : 0<z := lt_of_lt_of_le (outer_lower_positive hq).1 hl
  have hWhi : Whi q=1+(q-1)*(tau0 q-1/(5*q)) := by unfold Whi; ring
  have hWlo : Wlo q=(q-1)^2+1-(q-1)*(sigma0 q-1/(5*q)) := by
    unfold Wlo sigma0
    field_simp
    ring
  have hzq : z<q := by
    rw [hWhi] at hr
    have he := mul_lt_mul_of_pos_left hRhi ha
    nlinarith
  have hRa : 1≤(q-1)*(tau0 q-1/(5*q)) := by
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
theorem right_capture {q z : ℝ} (hq : 8≤q) (hl : Ulo q≤z) (hr : z≤Uhi q) :
    0<z ∧ z<2*q ∧
    |(q-2-z)/(q-1)|≤tau0 q-1/(5*q) ∧
    |((q-2)^2+z)/(q-1)|≤sigma0 q-1/(5*q) := by
  have ha : 0<q-1 := by linarith
  obtain ⟨hRlo,hRhi,hSlo⟩ := margin_bounds hq
  have hS0 : 0≤sigma0 q-1/(5*q) := by linarith
  have hz0 : 0<z := lt_of_lt_of_le (outer_lower_positive hq).2 hl
  have hUlo : Ulo q=q-2-(q-1)*(tau0 q-1/(5*q)) := by unfold Ulo; ring
  have hUhi : Uhi q=q-2+(q-1)*(tau0 q-1/(5*q)) := by unfold Uhi; ring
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

end ArithmeticTopology.PronicLimitCapture
#print axioms ArithmeticTopology.PronicLimitCapture.left_capture
#print axioms ArithmeticTopology.PronicLimitCapture.right_capture
