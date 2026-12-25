import ArithmeticTopology.CorePrefixExclusion

/-! Integer-complete forcing rules for the manuscript's L,U,Z guards. -/

namespace ArithmeticTopology.SeparatorGuardForcing
open SupportCoordinateBounds CorePrefixExclusion

private theorem exit_at_depth {h : ℕ} {c : ℂ} {s : ℝ×ℝ} (he : Exit h c s) (N : ℕ) :
    Escapes h c N s := by
  cases N with
  | zero => exact he
  | succ N => exact Or.inl he

/-- A positive L guard excludes every smaller integer digit. -/
theorem lower_guard_exit {h : ℕ} {c : ℂ} {s : ℝ×ℝ} {d e : ℤ}
    (hL : 0<(s.1-(d:ℝ)+1)*(c.re-1)^2-h) (he : e<d) :
    Exit h c (step c e s) := by
  have hdr : (e:ℝ)≤(d:ℝ)-1 := by exact_mod_cast (show e≤d-1 by omega)
  have hm := mul_nonneg (sub_nonneg.mpr hdr) (sq_nonneg (c.re-1))
  have ha := mul_le_mul_of_nonneg_right (le_abs_self (s.1-(e:ℝ))) (sq_nonneg (c.re-1))
  left
  dsimp [step]
  nlinarith

/-- A positive U guard excludes every larger integer digit. -/
theorem upper_guard_exit {h : ℕ} {c : ℂ} (hx : 1<c.re) {s : ℝ×ℝ} {d e : ℤ}
    (hU : 0<(-(step c d s).1+2*c.re-(h:ℝ))*(c.re-1)^2-h) (he : d<e) :
    Exit h c (step c e s) := by
  have hdr : (d:ℝ)+1≤(e:ℝ) := by exact_mod_cast (show d+1≤e by omega)
  have hm := mul_nonneg
    (mul_nonneg (show 0≤2*c.re by linarith) (sub_nonneg.mpr hdr)) (sq_nonneg (c.re-1))
  have ha := mul_le_mul_of_nonneg_right
    (neg_le_abs (2*c.re*(s.1-(e:ℝ))-(c.re^2+c.im^2)*s.2)) (sq_nonneg (c.re-1))
  right
  dsimp [step] at hU ⊢
  nlinarith

/-- Exact L,U guards force one integer digit, after which its proved finite
escape completes every branch of the original height alphabet. -/
theorem escapes_of_forced_digit {h : ℕ} {c : ℂ} (hx : 1<c.re) {s : ℝ×ℝ} {d : ℤ} {N : ℕ}
    (hL : 0<(s.1-(d:ℝ)+1)*(c.re-1)^2-h)
    (hU : 0<(-(step c d s).1+2*c.re-(h:ℝ))*(c.re-1)^2-h)
    (hn : Escapes h c N (step c d s)) : Escapes h c (N+1) s := by
  right
  intro e
  rcases lt_trichotomy e.val d with hel|heq|heg
  · exact exit_at_depth (lower_guard_exit hL hel) N
  · simpa only [heq] using hn
  · exact exit_at_depth (upper_guard_exit hx hU heg) N

/-- A positive Z guard is the negative S leaf exit. -/
theorem negative_s_guard_exit {h : ℕ} {c : ℂ} {s : ℝ×ℝ}
    (hZ : 0<(-s.1-(h:ℝ))*(c.re-1)^2-h) : Exit h c s := by
  have ha := mul_le_mul_of_nonneg_right (neg_le_abs s.1) (sq_nonneg (c.re-1))
  right
  dsimp
  nlinarith

/-- A positive W guard is the positive V leaf exit. -/
theorem positive_v_guard_exit {h : ℕ} {c : ℂ} {s : ℝ×ℝ}
    (hW : 0<s.2*(c.re-1)^2-h) : Exit h c s := by
  have ha := mul_le_mul_of_nonneg_right (le_abs_self s.2) (sq_nonneg (c.re-1))
  left
  dsimp
  linarith

/-- L followed by Z rejects the candidate digit and every larger choice;
no separate U hypothesis is needed at the final node. -/
theorem escapes_of_lower_and_reject {h : ℕ} {c : ℂ} (hx : 1<c.re)
    {s : ℝ×ℝ} {d : ℤ}
    (hL : 0<(s.1-(d:ℝ)+1)*(c.re-1)^2-h)
    (hZ : 0<(-(step c d s).1-(h:ℝ))*(c.re-1)^2-h) :
    Escapes h c 1 s := by
  have hU : 0<(-(step c d s).1+2*c.re-(h:ℝ))*(c.re-1)^2-h := by
    nlinarith [mul_nonneg (show 0≤2*c.re by linarith) (sq_nonneg (c.re-1))]
  exact escapes_of_forced_digit hx hL hU (N := 0) (negative_s_guard_exit hZ)

end ArithmeticTopology.SeparatorGuardForcing
