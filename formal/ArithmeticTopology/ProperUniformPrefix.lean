import ArithmeticTopology.SeparatorGuardForcing
import ArithmeticTopology.ProperUniformModel

/-! Integer-complete finite-prefix interpretations for all proper-curve pieces. -/
noncomputable section
namespace ArithmeticTopology.ProperUniformPrefix
open SupportCoordinateBounds CorePrefixExclusion SeparatorGuardForcing ProperUniformModel

def digit1 (p : ℤ) : ℤ := 2*p-1
def digit2 (p : ℤ) : ℤ := -p^2+2*p-2
def digit3 (p : ℤ) : ℤ := -p^2+3*p-2
def digit4 (p : ℤ) : ℤ := digit3 p+1

theorem step1 (p : ℤ) (c : ℂ) :
    step c (digit1 p) (2*c.re,1)=(S1 p c.re (c.re^2+c.im^2),V1 p c.re) := by
  ext <;> simp [step,S1,V1,d1,digit1]

theorem step2 (p : ℤ) (c : ℂ) :
    step c (digit2 p) (S1 p c.re (c.re^2+c.im^2),V1 p c.re)=(S2 p c.re (c.re^2+c.im^2),V2 p c.re (c.re^2+c.im^2)) := by
  ext <;> simp [step,S2,V2,d2,digit2]

theorem step3 (p : ℤ) (c : ℂ) :
    step c (digit3 p) (S2 p c.re (c.re^2+c.im^2),V2 p c.re (c.re^2+c.im^2))=(S3 p c.re (c.re^2+c.im^2),V3 p c.re (c.re^2+c.im^2)) := by
  ext <;> simp [step,S3,V3,d3,digit3]

theorem step4 (p : ℤ) (c : ℂ) :
    step c (digit4 p) (S3 p c.re (c.re^2+c.im^2),V3 p c.re (c.re^2+c.im^2))=(S4 p c.re (c.re^2+c.im^2),V4 p c.re (c.re^2+c.im^2)) := by
  ext <;> simp [step,S4,V4,d4,digit4,d3,digit3]

theorem force_one {h : ℕ} {p : ℤ} {c : ℂ} (hc : 1<c.re)
    (hh : (h:ℝ)=Q p)
    (hL : 0<first_lower p c.re (c.re^2+c.im^2))
    (hU : 0<first_larger_reject p c.re (c.re^2+c.im^2))
    {N : ℕ} (hn : Escapes h c N (S1 p c.re (c.re^2+c.im^2),V1 p c.re)) :
    Escapes h c (N+1) (2*c.re,1) := by
  apply escapes_of_forced_digit hc (d := digit1 p)
  · dsimp [first_lower,H,digit1,d1] at hL ⊢
    push_cast
    rw [hh]
    nlinarith
  · rw [step1]
    simpa [first_larger_reject,H,hh] using hU
  · rw [step1]
    exact hn

theorem force_two {h : ℕ} {p : ℤ} {c : ℂ} (hc : 1<c.re)
    (hh : (h:ℝ)=Q p)
    (hL : 0<second_lower p c.re (c.re^2+c.im^2))
    (hU : 0<second_larger_reject p c.re (c.re^2+c.im^2))
    {N : ℕ} (hn : Escapes h c N (S2 p c.re (c.re^2+c.im^2),V2 p c.re (c.re^2+c.im^2))) :
    Escapes h c (N+1) (S1 p c.re (c.re^2+c.im^2),V1 p c.re) := by
  apply escapes_of_forced_digit hc (d := digit2 p)
  · simpa [second_lower,H,hh,digit2,d2] using hL
  · rw [step2]
    simpa [second_larger_reject,H,hh] using hU
  · rw [step2]
    exact hn

theorem force_three {h : ℕ} {p : ℤ} {c : ℂ} (hc : 1<c.re)
    (hh : (h:ℝ)=Q p)
    (hL : 0<third_lower p c.re (c.re^2+c.im^2))
    (hU : 0<third_larger_reject p c.re (c.re^2+c.im^2))
    {N : ℕ} (hn : Escapes h c N (S3 p c.re (c.re^2+c.im^2),V3 p c.re (c.re^2+c.im^2))) :
    Escapes h c (N+1) (S2 p c.re (c.re^2+c.im^2),V2 p c.re (c.re^2+c.im^2)) := by
  apply escapes_of_forced_digit hc (d := digit3 p)
  · simpa [third_lower,H,hh,digit3,d3] using hL
  · rw [step3]
    simpa [third_larger_reject,H,hh] using hU
  · rw [step3]
    exact hn

/-- Four digits suffice for both the lower graph and the horizontal connector. -/
theorem lower_connector_not_mem_core {h : ℕ} (hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL1 : 0<first_lower p c.re (c.re^2+c.im^2))
    (hU1 : 0<first_larger_reject p c.re (c.re^2+c.im^2))
    (hL2 : 0<second_lower p c.re (c.re^2+c.im^2))
    (hU2 : 0<second_larger_reject p c.re (c.re^2+c.im^2))
    (hL3 : 0<third_lower p c.re (c.re^2+c.im^2))
    (hU3 : 0<third_larger_reject p c.re (c.re^2+c.im^2))
    (hL4 : 0<fourth_lower p c.re (c.re^2+c.im^2))
    (hZ4 : 0<fourth_reject p c.re (c.re^2+c.im^2)) : c∉coreClosure (h:ℤ) := by
  apply escapes_not_mem_core hh1 hc
  apply force_one hc hh hL1 hU1
  apply force_two hc hh hL2 hU2
  apply force_three hc hh hL3 hU3
  apply escapes_of_lower_and_reject hc (d := digit4 p)
  · dsimp [fourth_lower,H,digit4,digit3,d3] at hL4 ⊢
    push_cast
    rw [hh]
    nlinarith
  · rw [step4]
    simpa [fourth_reject,H,hh] using hZ4

/-- On C the third digit must increase by one and every such choice escapes. -/
theorem upper_C_not_mem_core {h : ℕ} (hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL1 : 0<first_lower p c.re (c.re^2+c.im^2))
    (hU1 : 0<first_larger_reject p c.re (c.re^2+c.im^2))
    (hL2 : 0<second_lower p c.re (c.re^2+c.im^2))
    (hU2 : 0<second_larger_reject p c.re (c.re^2+c.im^2))
    (hL3 : 0<third_lower_plus_one p c.re (c.re^2+c.im^2))
    (hZ3 : 0<third_larger_reject p c.re (c.re^2+c.im^2)) : c∉coreClosure (h:ℤ) := by
  apply escapes_not_mem_core hh1 hc
  apply force_one hc hh hL1 hU1
  apply force_two hc hh hL2 hU2
  apply escapes_of_lower_and_reject hc (d := digit3 p+1)
  · dsimp [third_lower_plus_one,H,digit3,d3] at hL3 ⊢
    push_cast
    rw [hh]
    nlinarith
  · dsimp [step,third_larger_reject,S3,V3,H,digit3,d3] at hZ3 ⊢
    push_cast
    rw [hh]
    nlinarith

/-- On E every first digit is excluded immediately. -/
theorem upper_E_not_mem_core {h : ℕ} (hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL : 0<first_lower_plus_one p c.re (c.re^2+c.im^2))
    (hZ : 0<first_larger_reject p c.re (c.re^2+c.im^2)) : c∉coreClosure (h:ℤ) := by
  apply escapes_not_mem_core hh1 hc
  apply escapes_of_lower_and_reject hc (d := digit1 p+1)
  · dsimp [first_lower_plus_one,H,digit1,d1] at hL ⊢
    push_cast
    rw [hh]
    nlinarith
  · dsimp [step,first_larger_reject,S1,V1,H,digit1,d1] at hZ ⊢
    push_cast
    rw [hh]
    nlinarith

/-- On D every possible second and third integer digit is handled by a
monotone affine upper bound for the actual third S coordinate. -/
theorem upper_D_not_mem_core {h : ℕ} (hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL1 : 0<first_lower p c.re (c.re^2+c.im^2))
    (hU1 : 0<first_larger_reject p c.re (c.re^2+c.im^2))
    (hL2 : 0<second_lower_plus_one p c.re (c.re^2+c.im^2))
    (hZ : 0<second_plus_any_third_reject p c.re (c.re^2+c.im^2))
    (hM : 0<monotonicity_d2 p c.re (c.re^2+c.im^2)) : c∉coreClosure (h:ℤ) := by
  apply escapes_not_mem_core hh1 hc
  apply force_one hc hh hL1 hU1 (N := 2)
  right
  intro e
  by_cases he : e.val<digit2 p+1
  · left
    apply lower_guard_exit (d := digit2 p+1) _ he
    dsimp [second_lower_plus_one,H,digit2,d2] at hL2 ⊢
    push_cast
    rw [hh]
    nlinarith
  · right
    intro f
    apply negative_s_guard_exit
    have he0 : 0≤(e.val:ℝ)-(digit2 p+1:ℤ) := by
      exact_mod_cast (show (0:ℤ)≤e.val-(digit2 p+1) by omega)
    have hf0 : 0≤(f.val:ℝ)+(h:ℝ) := by
      have hf := (show -(h:ℤ)≤f.val from f.property.1)
      exact_mod_cast (show (0:ℤ)≤f.val+h by omega)
    have hmono := mul_nonneg (le_of_lt hM) he0
    have hlast := mul_nonneg (show 0≤2*c.re by linarith) hf0
    have hid :
        (step c f.val (step c e.val (S1 p c.re (c.re^2+c.im^2),V1 p c.re))).1 =
        S3max p c.re (c.re^2+c.im^2)-
          monotonicity_d2 p c.re (c.re^2+c.im^2)*((e.val:ℝ)-(digit2 p+1:ℤ))-
          2*c.re*((f.val:ℝ)+(h:ℝ)) := by
      simp [step,S3max,S2,V2,monotonicity_d2,digit2,d2,hh]
      ring
    have hle : (step c f.val (step c e.val (S1 p c.re (c.re^2+c.im^2),V1 p c.re))).1 ≤
        S3max p c.re (c.re^2+c.im^2) := by rw [hid]; linarith
    have hm := mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (c.re-1))
    dsimp [second_plus_any_third_reject,H] at hZ
    rw [hh]
    linarith

end ArithmeticTopology.ProperUniformPrefix
