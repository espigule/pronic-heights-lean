import ArithmeticTopology.PronicPhaseNormalization

/-! The central half-window controls both the actual phase displacement and
the parameter error at every scale, without a limiting argument. -/
noncomputable section
namespace ArithmeticTopology.PronicHalfWindow
open PronicPhaseNormalization

theorem phase_bounds {q : ℤ} {x : ℝ} {m : ℕ} (hx : 1≤x) (hm : 1≤m)
    (hl : -(1:ℝ)/2≤x^m*(2*phase q x m-1))
    (hr : x^m*(2*phase q x m-1)≤0) :
    1/4≤phase q x m ∧ phase q x m≤1/2 ∧
      0<(q:ℝ)-x ∧ x*(1/2-phase q x m)≤(q:ℝ)-x := by
  have hx0 : 0<x := by linarith
  have hp0 : 0<x^m := pow_pos hx0 m
  have hp1 : 1≤x^m := one_le_pow₀ hx
  have ha : phase q x m≤1/2 := by nlinarith
  have hneg := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp1)
    (show 2*phase q x m-1≤0 by linarith)
  have ha0 : 1/4≤phase q x m := by nlinarith
  have hd : 0<(q:ℝ)-x := by
    have he : 0<((q:ℝ)-x)*x^(m-1) := by change 0<phase q x m; linarith
    exact (mul_pos_iff_of_pos_right (pow_pos hx0 _)).mp he
  have he : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
  have hid : ((q:ℝ)-x)*(-(x^m*(2*phase q x m-1))) =
      2*phase q x m*(x*(1/2-phase q x m)) := by
    rw [he]
    dsimp [phase]
    ring
  have ht := mul_le_mul_of_nonneg_left (show -(x^m*(2*phase q x m-1))≤1/2 by linarith) hd.le
  rw [hid] at ht
  have hsmall := mul_nonneg (show 0≤phase q x m-1/4 by linarith)
    (mul_nonneg hx0.le (show 0≤1/2-phase q x m by linarith))
  exact ⟨ha0,ha,hd,by nlinarith⟩

theorem parameter_bound {q : ℤ} {x ρ : ℝ} {m : ℕ} (hρ : 0<ρ)
    (hx : ρ≤x) (hd : 0≤(q:ℝ)-x) (ha : phase q x m≤1/2) :
    (q:ℝ)-x≤1/(2*ρ^(m-1)) := by
  have hp := pow_le_pow_left₀ hρ.le hx (m-1)
  have hb := mul_le_mul_of_nonneg_left hp hd
  have hr : 0<2*ρ^(m-1) := by positivity
  apply (le_div_iff₀ hr).mpr
  dsimp [phase] at ha
  nlinarith

end ArithmeticTopology.PronicHalfWindow
#print axioms ArithmeticTopology.PronicHalfWindow.phase_bounds
#print axioms ArithmeticTopology.PronicHalfWindow.parameter_bound
