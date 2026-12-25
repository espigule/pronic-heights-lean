import ArithmeticTopology.PronicFixedNumerics

/-! Coarse fixed-layer coefficients valid from q=4 onward. -/
noncomputable section
namespace ArithmeticTopology.PronicLowFixedNumerics

theorem ratios {q x : ℝ} (hq : 4≤q) (hx : q-1/2≤x) :
    0<1/(x-1) ∧ 1/(x-1)≤2/5 ∧
    0<(q-1)/(x-1) ∧ (q-1)/(x-1)≤6/5 ∧
    0<q/(q-1) ∧ q/(q-1)≤4/3 ∧
    0<q/x ∧ q/x≤8/7 ∧ 0<1/(q-1) ∧ 1/(q-1)≤1/3 := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have ha : 0<q-1 := by linarith
  have hq0 : 0<q := by linarith
  refine ⟨by positivity,(div_le_iff₀ hr).mpr (by linarith),
    by positivity,(div_le_iff₀ hr).mpr (by linarith),
    by positivity,(div_le_iff₀ ha).mpr (by linarith),
    by positivity,(div_le_iff₀ hx0).mpr (by linarith),
    by positivity,(div_le_iff₀ ha).mpr (by linarith)⟩

theorem rational_coefficient {q x : ℝ} (hq : 4≤q) (hx : q-1/2≤x) :
    2*(q-1)/(x-1)^2+(q-1)/(x-1)+2*q/((q-1)*(x-1))<4 := by
  obtain ⟨ht0,ht,ha0,ha,hb0,hb,_,_,_,_⟩ := ratios hq hx
  calc
    _ = 2*((q-1)/(x-1))*(1/(x-1))+(q-1)/(x-1)+2*(q/(q-1))*(1/(x-1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
    _ ≤ 2*(6/5:ℝ)*(2/5)+6/5+2*(4/3)*(2/5) := by gcongr
    _ < 4 := by norm_num

theorem nonlinear_coefficients {q x M : ℝ} (hq : 4≤q) (hx : q-1/2≤x)
    (hm : 11≤M) :
    (5*q)/(8*x)*(3/(x-1)^2+(2*M+4)/(x-1))≤M ∧
    q/x*(1/(3*(x-1)^2)+(2*M+2/3)/(x-1))≤M := by
  obtain ⟨ht0,ht,_,_,_,_,hp0,hp,_,_⟩ := ratios hq hx
  constructor
  · calc
      _ = (5/8)*(q/x)*(3*(1/(x-1))^2+(2*M+4)*(1/(x-1))) := by
        simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
      _ ≤ (5/8:ℝ)*(8/7)*(3*(2/5)^2+(2*M+4)*(2/5)) := by gcongr
      _ ≤ _ := by nlinarith
  · calc
      _ = (q/x)*((1/3)*(1/(x-1))^2+(2*M+2/3)*(1/(x-1))) := by
        simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
      _ ≤ (8/7:ℝ)*((1/3)*(2/5)^2+(2*M+2/3)*(2/5)) := by gcongr
      _ ≤ _ := by nlinarith

theorem coordinate_coefficient {q x : ℝ} (hq : 4≤q) (hx : q-1/2≤x) :
    2*q/(x*(q-1))<1 := by
  obtain ⟨_,_,_,_,_,_,hp0,hp,hi0,hi⟩ := ratios hq hx
  calc
    _ = 2*(q/x)*(1/(q-1)) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ 2*(8/7:ℝ)*(1/3) := by gcongr
    _ < 1 := by norm_num

theorem layer_coefficient {q x : ℝ} (hq : 4≤q) (hx : q-1/2≤x) :
    1/(2*(x-1)^2*(q-1))+1/(4*(x-1)*(q-1))<1/16 := by
  obtain ⟨ht0,ht,_,_,_,_,_,_,hi0,hi⟩ := ratios hq hx
  calc
    _ = (1/2)*(1/(x-1))^2*(1/(q-1))+(1/4)*(1/(x-1))*(1/(q-1)) := by
      simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
    _ ≤ (1/2:ℝ)*(2/5)^2*(1/3)+(1/4)*(2/5)*(1/3) := by gcongr
    _ < 1/16 := by norm_num

end ArithmeticTopology.PronicLowFixedNumerics
#print axioms ArithmeticTopology.PronicLowFixedNumerics.ratios
#print axioms ArithmeticTopology.PronicLowFixedNumerics.rational_coefficient
#print axioms ArithmeticTopology.PronicLowFixedNumerics.nonlinear_coefficients
#print axioms ArithmeticTopology.PronicLowFixedNumerics.coordinate_coefficient
#print axioms ArithmeticTopology.PronicLowFixedNumerics.layer_coefficient
