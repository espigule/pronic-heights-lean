import ArithmeticTopology.PronicSuffixSharp

noncomputable section
namespace ArithmeticTopology.PronicSuffixBounds
open CentralWords PronicSuffixStability

private theorem step_bound {q C D : ℝ} {s : ℝ×ℝ} {d : ℤ}
    (hq : 0≤q) (hs : TraceBound C s) (hd : |(d:ℝ)|≤D) :
    TraceBound (3*q*C+2*D) (step q s d) := by
  have hC : 0≤C := (abs_nonneg _).trans hs.1
  have hD : 0≤D := (abs_nonneg _).trans hd
  have hV : |q*(s.1+s.2)-(d:ℝ)|≤q*C+D := by
    calc
      _ ≤ |q*(s.1+s.2)|+|(d:ℝ)| := abs_sub _ _
      _ = q*|s.1+s.2|+|(d:ℝ)| := by rw [abs_mul,abs_of_nonneg hq]
      _ ≤ q*C+D := add_le_add (mul_le_mul_of_nonneg_left hs.2 hq) hd
  have hPV : |q*s.2|≤q*C := by
    rw [abs_mul,abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left hs.1 hq
  have hVi : (step q s d).2=q*(s.1+s.2)-(d:ℝ) := by dsimp [step]; ring
  have hSi : (step q s d).1+(step q s d).2=2*(q*(s.1+s.2)-(d:ℝ))-q*s.2 := by dsimp [step]; ring
  constructor
  · rw [hVi]
    nlinarith only [hV,mul_nonneg hq hC,hD]
  · rw [hSi]
    calc
      _ ≤ |2*(q*(s.1+s.2)-(d:ℝ))|+|q*s.2| := abs_sub _ _
      _ = 2*|q*(s.1+s.2)-(d:ℝ)|+|q*s.2| := by rw [abs_mul]; norm_num
      _ ≤ 2*(q*C+D)+q*C := by linarith
      _ = _ := by ring

theorem twice_bound {q : ℝ} {s : ℝ×ℝ} {d e : ℤ} (hq : 1≤q)
    (hs : TraceBound q s) (hd : |(d:ℝ)|≤q^2) (he : |(e:ℝ)|≤q^2) :
    TraceBound (17*q^3) (run q s [d,e]) := by
  have hq0 : 0≤q := by linarith
  have h1 := step_bound hq0 hs hd
  have hi1 : 3*q*q+2*q^2=5*q^2 := by ring
  rw [hi1] at h1
  have h2 := step_bound hq0 h1 he
  have hb : 3*q*(5*q^2)+2*q^2≤17*q^3 := by
    nlinarith only [mul_nonneg (sq_nonneg q) (show 0≤q-1 by linarith)]
  exact ⟨h2.1.trans hb,h2.2.trans hb⟩

theorem three_suffix_error {x q D E : ℝ} {s t : ℝ×ℝ} (d e f : ℤ)
    (hq : 1≤q) (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D)
    (he : TraceError E s t) (hc : TraceBound q t)
    (hd : |(d:ℝ)|≤q^2) (he' : |(e:ℝ)|≤q^2) :
    TraceError (q^3*(15*E+90*D)) (run x s [d,e,f]) (run q t [d,e,f]) := by
  have h2 := PronicSuffixSharp.two_suffix_error d e hx hxq hD he hc hd
  have hc2 := twice_bound hq hc hd he'
  have h3 := step_error f hx hxq hD h2 hc2
  have hi : 3*q*(5*q^2*E+(10*q*q+3*q^2)*D)+3*D*(17*q^3)=q^3*(15*E+90*D) := by ring
  rw [hi] at h3
  exact h3

end ArithmeticTopology.PronicSuffixBounds
#print axioms ArithmeticTopology.PronicSuffixBounds.twice_bound
#print axioms ArithmeticTopology.PronicSuffixBounds.three_suffix_error
