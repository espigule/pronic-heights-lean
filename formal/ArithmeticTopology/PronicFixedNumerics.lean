import ArithmeticTopology.PronicEnvelopeBounds

/-! Corrected elementary coefficients for the two fixed outer offsets. -/
noncomputable section
namespace ArithmeticTopology.PronicFixedNumerics
open PronicEnvelopeBounds

/-- The fixed rational traces have drift coefficient below two. -/
theorem rational_coefficient {q x : ℝ} (hq : 8≤q) (hx : q-1/2≤x) :
    2*(q-1)/(x-1)^2+(q-1)/(x-1)+2*q/((q-1)*(x-1))<2 := by
  obtain ⟨ht0,ht,ha0,ha,hb0,hb,_,_,_,_⟩ := ratio_bounds hq hx
  calc
    _ = 2*((q-1)/(x-1))*(1/(x-1))+(q-1)/(x-1)+2*(q/(q-1))*(1/(x-1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
    _ ≤ 2*(14/13:ℝ)*(2/13)+14/13+2*(8/7)*(2/13) := by gcongr
    _ < 2 := by norm_num

/-- The two corrected nonlinear estimates both have the same small
coefficient. The U estimate has denominator x, not x squared. -/
theorem nonlinear_coefficients {q x M : ℝ} (hq : 8≤q) (hx : q-1/2≤x)
    (hm : 4≤M) :
    (5*q)/(8*x)*(3/(x-1)^2+(2*M+4)/(x-1))≤M/3+1/8 ∧
    q/x*(1/(3*(x-1)^2)+(2*M+2/3)/(x-1))≤M/3+1/8 := by
  obtain ⟨ht0,ht,_,_,_,_,hp0,hp,_,_⟩ := ratio_bounds hq hx
  constructor
  · calc
      _ = (5/8)*(q/x)*(3*(1/(x-1))^2+(2*M+4)*(1/(x-1))) := by
        simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
      _ ≤ (5/8:ℝ)*(16/15)*(3*(2/13)^2+(2*M+4)*(2/13)) := by gcongr
      _ ≤ _ := by nlinarith
  · calc
      _ = (q/x)*((1/3)*(1/(x-1))^2+(2*M+2/3)*(1/(x-1))) := by
        simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
      _ ≤ (16/15:ℝ)*((1/3)*(2/13)^2+(2*M+2/3)*(2/13)) := by gcongr
      _ ≤ _ := by nlinarith

/-- Passing from the physical z coordinate to the same central coordinate
costs less than delta/3 at the nonzero fixed offset. -/
theorem coordinate_coefficient {q x : ℝ} (hq : 8≤q) (hx : q-1/2≤x) :
    2*q/(x*(q-1))<1/3 := by
  have ha : 0<q-1 := by linarith
  have hi : 1/(q-1)≤1/7 := (div_le_iff₀ ha).mpr (by linarith)
  have hp := (ratio_bounds hq hx).2.2.2.2.2.2.2.1
  have hp0 := (ratio_bounds hq hx).2.2.2.2.2.2.1
  calc
    _ = 2*(q/x)*(1/(q-1)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ 2*(16/15:ℝ)*(1/7) := by gcongr
    _ < 1/3 := by norm_num

/-- The common zero-phase layer drift has coefficient below 1/16. -/
theorem layer_coefficient {q x : ℝ} (hq : 8≤q) (hx : q-1/2≤x) :
    1/(2*(x-1)^2*(q-1))+1/(4*(x-1)*(q-1))<1/16 := by
  have ha : 0<q-1 := by linarith
  have hi : 1/(q-1)≤1/7 := (div_le_iff₀ ha).mpr (by linarith)
  have ht := (ratio_bounds hq hx).2.1
  have ht0 := (ratio_bounds hq hx).1
  calc
    _ = (1/2)*(1/(x-1))^2*(1/(q-1))+(1/4)*(1/(x-1))*(1/(q-1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
    _ ≤ (1/2:ℝ)*(2/13)^2*(1/7)+(1/4)*(2/13)*(1/7) := by gcongr
    _ < 1/16 := by norm_num

end ArithmeticTopology.PronicFixedNumerics
#print axioms ArithmeticTopology.PronicFixedNumerics.rational_coefficient
#print axioms ArithmeticTopology.PronicFixedNumerics.nonlinear_coefficients
#print axioms ArithmeticTopology.PronicFixedNumerics.coordinate_coefficient
#print axioms ArithmeticTopology.PronicFixedNumerics.layer_coefficient
