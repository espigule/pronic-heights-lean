import ArithmeticTopology.CentralWords

/-! Quantitative propagation through the actual digit iteration in the
manuscript's (V,S) coordinates, including variation of the parameter. -/
noncomputable section
namespace ArithmeticTopology.PronicSuffixStability
open CentralWords

def TraceError (E : ℝ) (s t : ℝ × ℝ) : Prop :=
  |s.2-t.2|≤E ∧ |(s.1+s.2)-(t.1+t.2)|≤E

def TraceBound (C : ℝ) (t : ℝ × ℝ) : Prop :=
  |t.2|≤C ∧ |t.1+t.2|≤C

private theorem product_error {x q D E C v v₀ : ℝ}
    (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D)
    (he : |v-v₀|≤E) (hc : |v₀|≤C) :
    |x*v-q*v₀|≤q*E+D*C := by
  have hE : 0≤E := (abs_nonneg _).trans he
  have hC : 0≤C := (abs_nonneg _).trans hc
  have hd : 0≤D := (abs_nonneg _).trans hD
  calc
    |x*v-q*v₀| = |x*(v-v₀)+(x-q)*v₀| := by congr 1; ring
    _ ≤ |x*(v-v₀)|+|(x-q)*v₀| := abs_add _ _
    _ = x * |v-v₀| + |x-q| * |v₀| := by rw [abs_mul,abs_mul,abs_of_nonneg hx]
    _ ≤ x*E+D*C := add_le_add (mul_le_mul_of_nonneg_left he hx)
      (mul_le_mul hD hc (abs_nonneg _) hd)
    _ ≤ q*E+D*C := add_le_add_right (mul_le_mul_of_nonneg_right hxq hE) _

/-- The same integer digit cancels from the difference; no digit bound is
needed for this propagation estimate. -/
theorem step_error {x q D E C : ℝ} {s t : ℝ×ℝ} (d : ℤ)
    (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D)
    (he : TraceError E s t) (hc : TraceBound C t) :
    TraceError (3*q*E+3*D*C) (step x s d) (step q t d) := by
  have hV := product_error hx hxq hD he.1 hc.1
  have hS := product_error hx hxq hD he.2 hc.2
  have hE : 0≤E := (abs_nonneg _).trans he.1
  have hC : 0≤C := (abs_nonneg _).trans hc.1
  have hd : 0≤D := (abs_nonneg _).trans hD
  have hq : 0≤q := hx.trans hxq
  have hb : 0≤q*E+D*C := by positivity
  constructor
  · have hid : (step x s d).2-(step q t d).2 =
        x*(s.1+s.2)-q*(t.1+t.2) := by dsimp [step]; ring
    rw [hid]
    linarith
  · have hid : ((step x s d).1+(step x s d).2)-
        ((step q t d).1+(step q t d).2) =
        2*(x*(s.1+s.2)-q*(t.1+t.2))-(x*s.2-q*t.2) := by dsimp [step]; ring
    rw [hid]
    calc
      _ ≤ |2*(x*(s.1+s.2)-q*(t.1+t.2))|+|x*s.2-q*t.2| := abs_sub _ _
      _ = 2*|x*(s.1+s.2)-q*(t.1+t.2)|+|x*s.2-q*t.2| := by rw [abs_mul]; norm_num
      _ ≤ 2*(q*E+D*C)+(q*E+D*C) := by linarith
      _ = _ := by ring

/-- Two suffix digits amplify a base error by at most 9q². The parameter
drift costs 42q²D when the limiting states have the manuscript's bounds. -/
theorem two_suffix_error {x q D E : ℝ} {s t : ℝ×ℝ} (d e : ℤ)
    (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D)
    (he : TraceError E s t) (hc : TraceBound (2*q) t)
    (hc₁ : TraceBound (8*q^2) (step q t d)) :
    TraceError (9*q^2*E+42*q^2*D) (run x s [d,e]) (run q t [d,e]) := by
  have h₁ := step_error d hx hxq hD he hc
  have h₂ := step_error e hx hxq hD h₁ hc₁
  have hi : 3*q*(3*q*E+3*D*(2*q))+3*D*(8*q^2)=9*q^2*E+42*q^2*D := by ring
  rw [hi] at h₂
  exact h₂

end ArithmeticTopology.PronicSuffixStability
#print axioms ArithmeticTopology.PronicSuffixStability.step_error
#print axioms ArithmeticTopology.PronicSuffixStability.two_suffix_error
