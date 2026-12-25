import ArithmeticTopology.PronicSuffixStability

/-! Exact two-digit propagation avoids composing two coarse norm bounds. -/
noncomputable section
namespace ArithmeticTopology.PronicSuffixSharp
open CentralWords PronicSuffixStability

private theorem linear_bound {u v E : ℝ} (hu : |u|≤E) (hv : |v|≤E)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) : |a*u-b*v|≤(a+b)*E := by
  calc
    _ ≤ |a*u|+|b*v| := abs_sub _ _
    _ = a*|u|+b*|v| := by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*E+b*E := add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = _ := by ring

private theorem product_error {x q D E C v v₀ : ℝ}
    (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D)
    (he : |v-v₀|≤E) (hc : |v₀|≤C) :
    |x*v-q*v₀|≤q*E+D*C := by
  have hE : 0≤E := (abs_nonneg _).trans he
  have hd : 0≤D := (abs_nonneg _).trans hD
  calc
    _ = |x*(v-v₀)+(x-q)*v₀| := by congr 1; ring
    _ ≤ |x*(v-v₀)|+|(x-q)*v₀| := abs_add _ _
    _ = x * |v-v₀| + |x-q| * |v₀| := by rw [abs_mul,abs_mul,abs_of_nonneg hx]
    _ ≤ x*E+D*C := add_le_add (mul_le_mul_of_nonneg_left he hx)
      (mul_le_mul hD hc (abs_nonneg _) hd)
    _ ≤ q*E+D*C := add_le_add_right (mul_le_mul_of_nonneg_right hxq hE) _

theorem two_suffix_error {x q D E C : ℝ} {s t : ℝ×ℝ} (d e : ℤ)
    (hx : 0≤x) (hxq : x≤q) (hD : |x-q|≤D)
    (he : TraceError E s t) (hc : TraceBound C t) (hd : |(d:ℝ)|≤q^2) :
    TraceError (5*q^2*E+(10*q*C+3*q^2)*D) (run x s [d,e]) (run q t [d,e]) := by
  have hq : 0≤q := hx.trans hxq
  have hDD : 0≤D := (abs_nonneg _).trans hD
  have hE : 0≤E := (abs_nonneg _).trans he.1
  have hC : 0≤C := (abs_nonneg _).trans hc.1
  have hpow : x^2≤q^2 := by nlinarith only [hx,hxq,hq]
  have hpowD : |x^2-q^2|≤2*q*D := by
    calc
      _ = |(x-q)*(x+q)| := by congr 1; ring
      _ = |x-q| * (x+q) := by rw [abs_mul,abs_of_nonneg (by linarith : 0≤x+q)]
      _ ≤ D*(2*q) := mul_le_mul hD (by linarith : x+q≤2*q) (by linarith) hDD
      _ = _ := by ring
  have heV : |(2*(s.1+s.2)-s.2)-(2*(t.1+t.2)-t.2)|≤3*E := by
    have hb := linear_bound he.2 he.1 (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1)
    convert hb using 1 <;> ring
  have heS : |(3*(s.1+s.2)-2*s.2)-(3*(t.1+t.2)-2*t.2)|≤5*E := by
    have hb := linear_bound he.2 he.1 (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤2)
    convert hb using 1 <;> ring
  have hcV : |2*(t.1+t.2)-t.2|≤3*C := by
    have hb := linear_bound hc.2 hc.1 (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤1)
    convert hb using 1 <;> ring
  have hcS : |3*(t.1+t.2)-2*t.2|≤5*C := by
    have hb := linear_bound hc.2 hc.1 (by norm_num : (0:ℝ)≤3) (by norm_num : (0:ℝ)≤2)
    convert hb using 1
    ring
  have hV := product_error (sq_nonneg x) hpow hpowD heV hcV
  have hS := product_error (sq_nonneg x) hpow hpowD heS hcS
  have hdd : |(x-q)*(d:ℝ)|≤D*q^2 := by
    rw [abs_mul]
    exact mul_le_mul hD hd (abs_nonneg _) hDD
  have hdd2 : |2*((x-q)*(d:ℝ))|≤2*D*q^2 := by
    rw [abs_mul]
    norm_num
    nlinarith only [hdd]
  have hdd3 : |3*((x-q)*(d:ℝ))|≤3*D*q^2 := by
    rw [abs_mul]
    norm_num
    nlinarith only [hdd]
  constructor
  · have hi : (run x s [d,e]).2-(run q t [d,e]).2 =
        (x^2*(2*(s.1+s.2)-s.2)-q^2*(2*(t.1+t.2)-t.2))-2*((x-q)*(d:ℝ)) := by
      dsimp [run,step]; ring
    rw [hi]
    have hab := abs_sub (x^2*(2*(s.1+s.2)-s.2)-q^2*(2*(t.1+t.2)-t.2)) (2*((x-q)*(d:ℝ)))
    nlinarith only [hab,hV,hdd2,mul_nonneg (sq_nonneg q) hE,
      mul_nonneg (sq_nonneg q) hDD,mul_nonneg (mul_nonneg hq hC) hDD]
  · have hi : ((run x s [d,e]).1+(run x s [d,e]).2)-
        ((run q t [d,e]).1+(run q t [d,e]).2) =
        (x^2*(3*(s.1+s.2)-2*s.2)-q^2*(3*(t.1+t.2)-2*t.2))-3*((x-q)*(d:ℝ)) := by
      dsimp [run,step]; ring
    rw [hi]
    have hab := abs_sub (x^2*(3*(s.1+s.2)-2*s.2)-q^2*(3*(t.1+t.2)-2*t.2)) (3*((x-q)*(d:ℝ)))
    nlinarith only [hab,hS,hdd3]

end ArithmeticTopology.PronicSuffixSharp
#print axioms ArithmeticTopology.PronicSuffixSharp.two_suffix_error
