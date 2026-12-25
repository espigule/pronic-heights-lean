import ArithmeticTopology.SeparatorGuardForcing
import ArithmeticTopology.BoundedUniformModel

/-! Integer residue selection and actual-prefix binding for uniform bounded curves. -/

noncomputable section
namespace ArithmeticTopology.BoundedUniformPrefix
open SupportCoordinateBounds CorePrefixExclusion SeparatorGuardForcing BoundedUniformModel

def residue (q : ℤ) : ℝ := (((6*q+5)%8 : ℤ):ℝ)/8
def thirdDigit (q : ℤ) : ℤ := -q^2+(6*q+5)/8

theorem residue_cases (q : ℤ) :
    residue q=1/8 ∨ residue q=3/8 ∨ residue q=5/8 ∨ residue q=7/8 := by
  have hr : (6*q+5)%8=1 ∨ (6*q+5)%8=3 ∨ (6*q+5)%8=5 ∨ (6*q+5)%8=7 := by omega
  rcases hr with hr|hr|hr|hr <;> norm_num [residue,hr]

theorem thirdDigit_cast (q : ℤ) : (thirdDigit q : ℝ)=b3 q (residue q) := by
  have hi : (8:ℝ)*(((6*q+5)/8:ℤ):ℝ)+(((6*q+5)%8:ℤ):ℝ)=6*(q:ℝ)+5 := by
    exact_mod_cast (show (8:ℤ)*((6*q+5)/8)+(6*q+5)%8=6*q+5 by omega)
  dsimp [thirdDigit,b3,residue]
  push_cast
  linarith

/-- All three selected digits fit even the stronger uniform-witness height. -/
theorem digits_admissible {q : ℤ} (hq : 5≤q) :
    |2*q|≤q^2-3 ∧ |-q^2+q|≤q^2-3 ∧ |thirdDigit q|≤q^2-3 := by
  have hr0 : 3≤(6*q+5)/8 := by omega
  have hr1 : (6*q+5)/8≤q := by omega
  simp only [abs_le,thirdDigit]
  constructor
  · constructor <;> nlinarith
  constructor <;> constructor <;> nlinarith

theorem first_step {q : ℕ} {v w : ℝ} {c : ℂ}
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w) :
    step c (2*(q:ℤ)) (2*c.re,1)=(S1 q v w,V1 q v w) := by
  have hR' : (X q v w)^2+c.im^2=R q v w := by simpa only [hx] using hR
  ext <;> simp [step,S1,V1,hx,hR']

theorem second_step {q : ℕ} {v w : ℝ} {c : ℂ}
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w) :
    step c (-(q:ℤ)^2+q) (S1 q v w,V1 q v w)=(S2 q v w,V2 q v w) := by
  have hR' : (X q v w)^2+c.im^2=R q v w := by simpa only [hx] using hR
  ext <;> simp [step,S2,V2,b2,hx,hR']

theorem third_step {q : ℕ} {v w : ℝ} {c : ℂ}
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w) :
    step c (thirdDigit q) (S2 q v w,V2 q v w)=
      (S3 q (residue q) v w,V3 q (residue q) v w) := by
  have hR' : (X q v w)^2+c.im^2=R q v w := by simpa only [hx] using hR
  ext <;> simp [step,S3,V3,thirdDigit_cast,hx,hR']

/-- Four raw model guards force the actual first two integer digits. -/
theorem two_forced {q : ℕ} {v w : ℝ} {c : ℂ} (hc : 1<c.re)
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w)
    (hL1 : 0<first_lower q v w) (hU1 : 0<reject_first_larger q v w)
    (hL2 : 0<second_lower q v w) (hU2 : 0<reject_second_larger q v w)
    {N : ℕ} (hn : Escapes (q^2) c N (S2 q v w,V2 q v w)) :
    Escapes (q^2) c (N+2) (2*c.re,1) := by
  apply escapes_of_forced_digit hc (d := 2*(q:ℤ))
  · dsimp
    push_cast
    rw [hx]
    dsimp [first_lower,H] at hL1
    nlinarith
  · rw [first_step hx hR]
    simpa [reject_first_larger,H,hx] using hU1
  · rw [first_step hx hR]
    apply escapes_of_forced_digit hc (d := -(q:ℤ)^2+q)
    · dsimp
      push_cast
      rw [hx]
      dsimp [second_lower,H,b2] at hL2
      nlinarith
    · rw [second_step hx hR]
      simpa [reject_second_larger,H,hx] using hU2
    · rw [second_step hx hR]
      exact hn

/-- The certified right side is excluded from the actual core after two digits. -/
theorem right_not_mem_core {q : ℕ} (hq : 1≤q) {v w : ℝ} {c : ℂ} (hc : 1<c.re)
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w)
    (hL1 : 0<first_lower q v w) (hU1 : 0<reject_first_larger q v w)
    (hL2 : 0<second_lower q v w) (hU2 : 0<reject_second_larger q v w)
    (hW : 0<reject_second_vertical q v w) : c∉coreClosure ((q:ℤ)^2) := by
  have hh : 1≤q^2 := by nlinarith
  have hn : Escapes (q^2) c 0 (S2 q v w,V2 q v w) := by
    apply positive_v_guard_exit
    simpa [reject_second_vertical,H,hx] using hW
  have he := two_forced hc hx hR hL1 hU1 hL2 hU2 hn
  simpa only [Nat.cast_pow] using escapes_not_mem_core hh hc he

/-- The certified left side and caps are excluded after three integer digits,
with the correct residue branch built into the actual third digit. -/
theorem left_top_not_mem_core {q : ℕ} (hq : 1≤q) {v w : ℝ} {c : ℂ} (hc : 1<c.re)
    (hx : c.re=X q v w) (hR : c.re^2+c.im^2=R q v w)
    (hL1 : 0<first_lower q v w) (hU1 : 0<reject_first_larger q v w)
    (hL2 : 0<second_lower q v w) (hU2 : 0<reject_second_larger q v w)
    (hL3 : 0<third_lower q (residue q) v w) (hZ3 : 0<reject_third q (residue q) v w) :
    c∉coreClosure ((q:ℤ)^2) := by
  have hh : 1≤q^2 := by nlinarith
  have hn : Escapes (q^2) c 1 (S2 q v w,V2 q v w) := by
    apply escapes_of_lower_and_reject hc (d := thirdDigit q)
    · simpa [third_lower,H,hx,thirdDigit_cast] using hL3
    · rw [third_step hx hR]
      simpa [reject_third,H,hx] using hZ3
  have he := two_forced hc hx hR hL1 hU1 hL2 hU2 hn
  simpa only [Nat.cast_pow] using escapes_not_mem_core hh hc he

end ArithmeticTopology.BoundedUniformPrefix
