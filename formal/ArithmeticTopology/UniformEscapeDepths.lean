import ArithmeticTopology.ProperUniformPrefix
import ArithmeticTopology.BoundedUniformPrefix

noncomputable section
namespace ArithmeticTopology.UniformEscapeDepths
open SupportCoordinateBounds CorePrefixExclusion SeparatorGuardForcing
namespace Proper
open ProperUniformPrefix ProperUniformModel

theorem lower_connector_escape {h : ℕ} (_hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL1 : 0<first_lower p c.re (c.re^2+c.im^2))
    (hU1 : 0<first_larger_reject p c.re (c.re^2+c.im^2))
    (hL2 : 0<second_lower p c.re (c.re^2+c.im^2))
    (hU2 : 0<second_larger_reject p c.re (c.re^2+c.im^2))
    (hL3 : 0<third_lower p c.re (c.re^2+c.im^2))
    (hU3 : 0<third_larger_reject p c.re (c.re^2+c.im^2))
    (hL4 : 0<fourth_lower p c.re (c.re^2+c.im^2))
    (hZ4 : 0<fourth_reject p c.re (c.re^2+c.im^2)) : Escapes h c 4 (2*c.re,1) := by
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


theorem upper_C_escape {h : ℕ} (_hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL1 : 0<first_lower p c.re (c.re^2+c.im^2))
    (hU1 : 0<first_larger_reject p c.re (c.re^2+c.im^2))
    (hL2 : 0<second_lower p c.re (c.re^2+c.im^2))
    (hU2 : 0<second_larger_reject p c.re (c.re^2+c.im^2))
    (hL3 : 0<third_lower_plus_one p c.re (c.re^2+c.im^2))
    (hZ3 : 0<third_larger_reject p c.re (c.re^2+c.im^2)) : Escapes h c 3 (2*c.re,1) := by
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


theorem upper_E_escape {h : ℕ} (_hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL : 0<first_lower_plus_one p c.re (c.re^2+c.im^2))
    (hZ : 0<first_larger_reject p c.re (c.re^2+c.im^2)) : Escapes h c 1 (2*c.re,1) := by
  apply escapes_of_lower_and_reject hc (d := digit1 p+1)
  · dsimp [first_lower_plus_one,H,digit1,d1] at hL ⊢
    push_cast
    rw [hh]
    nlinarith
  · dsimp [step,first_larger_reject,S1,V1,H,digit1,d1] at hZ ⊢
    push_cast
    rw [hh]
    nlinarith


theorem upper_D_escape {h : ℕ} (_hh1 : 1≤h) {p : ℤ} {c : ℂ}
    (hc : 1<c.re) (hh : (h:ℝ)=Q p)
    (hL1 : 0<first_lower p c.re (c.re^2+c.im^2))
    (hU1 : 0<first_larger_reject p c.re (c.re^2+c.im^2))
    (hL2 : 0<second_lower_plus_one p c.re (c.re^2+c.im^2))
    (hZ : 0<second_plus_any_third_reject p c.re (c.re^2+c.im^2))
    (hM : 0<monotonicity_d2 p c.re (c.re^2+c.im^2)) : Escapes h c 3 (2*c.re,1) := by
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


end Proper
namespace Bounded
open BoundedUniformPrefix BoundedUniformModel

theorem right_escape {q : ℕ} (_hq : 1≤q) {v w : ℝ} {c : ℂ} (hc : 1<c.re)
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w)
    (hL1 : 0<first_lower q v w) (hU1 : 0<reject_first_larger q v w)
    (hL2 : 0<second_lower q v w) (hU2 : 0<reject_second_larger q v w)
    (hW : 0<reject_second_vertical q v w) : Escapes (q^2) c 2 (2*c.re,1) := by
  have hn : Escapes (q^2) c 0 (S2 q v w,V2 q v w) := by
    apply positive_v_guard_exit
    simpa [reject_second_vertical,H,hx] using hW
  have he := two_forced hc hx hR hL1 hU1 hL2 hU2 hn
  exact he


theorem left_top_escape {q : ℕ} (_hq : 1≤q) {v w : ℝ} {c : ℂ} (hc : 1<c.re)
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w)
    (hL1 : 0<first_lower q v w) (hU1 : 0<reject_first_larger q v w)
    (hL2 : 0<second_lower q v w) (hU2 : 0<reject_second_larger q v w)
    (hL3 : 0<third_lower q (residue q) v w) (hZ3 : 0<reject_third q (residue q) v w) :
    Escapes (q^2) c 3 (2*c.re,1) := by
  have hn : Escapes (q^2) c 1 (S2 q v w,V2 q v w) := by
    apply escapes_of_lower_and_reject hc (d := thirdDigit q)
    · simpa [third_lower,H,hx,thirdDigit_cast] using hL3
    · rw [third_step hx hR]
      simpa [reject_third,H,hx] using hZ3
  have he := two_forced hc hx hR hL1 hU1 hL2 hU2 hn
  exact he


end Bounded
end ArithmeticTopology.UniformEscapeDepths
