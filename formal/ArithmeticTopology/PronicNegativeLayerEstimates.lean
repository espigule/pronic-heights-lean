import ArithmeticTopology.PronicLowFixedNumerics

set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicNegativeLayerEstimates

/-- A uniform nonlinear remainder estimate, including the negative fixed offsets. -/
theorem left_remainder {u u0 s r M k : ℝ} (hu0 : 0≤u0)
    (hu : u=(1-s)*u0) (hs : 0≤s) (hsu : s≤1/2) (hr : 0<r)
    (hM : 11≤M) (hk : |k|≤2) :
    |u*((1+s)/r^2+(-k-(2*M+k-2)*s)/r)-u0*(1/r^2-k/r)|≤
      u*s*(3/r^2+(2*M+8)/r) := by
  obtain ⟨hkl,hku⟩ := abs_le.mp hk
  have hu0' : 0≤u := by rw [hu]; exact mul_nonneg (by linarith) hu0
  have hus : 0≤u*s := mul_nonneg hu0' hs
  have hK : 0≤2*M+k-2 := by linarith
  have hdiff : u0*s≤2*(u*s) := by
    rw [hu]
    nlinarith [mul_nonneg hu0 (mul_nonneg hs (show 0≤1-2*s by linarith))]
  have hc0 : |1/r^2-k/r|≤1/r^2+2/r := by
    calc
      _ ≤ |1/r^2|+|k/r| := abs_sub _ _
      _ = 1/r^2+|k|/r := by rw [abs_of_nonneg (by positivity),abs_div,abs_of_pos hr]
      _ ≤ _ := by gcongr
  have hc1 : |1/r^2-(2*M+k-2)/r|≤1/r^2+(2*M+4)/r := by
    calc
      _ ≤ |1/r^2|+|(2*M+k-2)/r| := abs_sub _ _
      _ = 1/r^2+(2*M+k-2)/r := by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      _ ≤ _ := by gcongr; linarith
  have hid : u*((1+s)/r^2+(-k-(2*M+k-2)*s)/r)-u0*(1/r^2-k/r)=
      -(u0*s)*(1/r^2-k/r)+(u*s)*(1/r^2-(2*M+k-2)/r) := by rw [hu]; ring
  rw [hid]
  calc
    _ ≤ |-(u0*s)*(1/r^2-k/r)|+|(u*s)*(1/r^2-(2*M+k-2)/r)| := abs_add _ _
    _ = (u0*s)*|1/r^2-k/r|+(u*s)*|1/r^2-(2*M+k-2)/r| := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hu0 hs),abs_of_nonneg hus]
    _ ≤ (u0*s)*(1/r^2+2/r)+(u*s)*(1/r^2+(2*M+4)/r) := by gcongr
    _ ≤ (2*(u*s))*(1/r^2+2/r)+(u*s)*(1/r^2+(2*M+4)/r) := by gcongr
    _ = _ := by ring

theorem right_remainder {u u0 t r M k : ℝ} (hu0 : 0≤u0)
    (hu : u=(1+t)*u0) (ht : 0≤t) (hr : 0<r)
    (hM : 11≤M) (hk : |k|≤2) :
    |u*((1-t)/r^2+(-k+(2*M+k)*t)/r)-u0*(1/r^2-k/r)|≤
      u*t*(3/r^2+(2*M+8)/r) := by
  obtain ⟨hkl,hku⟩ := abs_le.mp hk
  have hu0' : 0≤u := by rw [hu]; positivity
  have hut : 0≤u*t := mul_nonneg hu0' ht
  have hK : 0≤2*M+k := by linarith
  have hdiff : u0*t≤u*t := by rw [hu]; nlinarith [mul_nonneg hu0 (sq_nonneg t)]
  have hc0 : |1/r^2-k/r|≤1/r^2+2/r := by
    calc
      _ ≤ |1/r^2|+|k/r| := abs_sub _ _
      _ = 1/r^2+|k|/r := by rw [abs_of_nonneg (by positivity),abs_div,abs_of_pos hr]
      _ ≤ _ := by gcongr
  have hc1 : |-1/r^2+(2*M+k)/r|≤1/r^2+(2*M+2)/r := by
    calc
      _ ≤ |-1/r^2|+|(2*M+k)/r| := abs_add _ _
      _ = 1/r^2+(2*M+k)/r := by rw [neg_div,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
      _ ≤ _ := by gcongr
  have hid : u*((1-t)/r^2+(-k+(2*M+k)*t)/r)-u0*(1/r^2-k/r)=
      (u0*t)*(1/r^2-k/r)+(u*t)*(-1/r^2+(2*M+k)/r) := by rw [hu]; ring
  rw [hid]
  calc
    _ ≤ |(u0*t)*(1/r^2-k/r)|+|(u*t)*(-1/r^2+(2*M+k)/r)| := abs_add _ _
    _ = (u0*t)*|1/r^2-k/r|+(u*t)*|-1/r^2+(2*M+k)/r| := by
      simp only [abs_mul,abs_of_nonneg hu0,abs_of_nonneg ht,abs_of_nonneg hu0']
    _ ≤ (u0*t)*(1/r^2+2/r)+(u*t)*(1/r^2+(2*M+2)/r) := by gcongr
    _ ≤ (u*t)*(1/r^2+2/r)+(u*t)*(1/r^2+(2*M+2)/r) := by gcongr
    _ = (u*t)*(2/r^2+(2*M+4)/r) := by ring
    _ ≤ _ := by gcongr <;> linarith

theorem nonlinear_coefficient {q x M : ℝ} (hq : 4≤q) (hx : q-1/2≤x)
    (hm : 11≤M) :
    q/x*(3/(x-1)^2+(2*M+8)/(x-1))≤2*M := by
  obtain ⟨ht0,ht,_,_,_,_,hp0,hp,_,_⟩ := PronicLowFixedNumerics.ratios hq hx
  calc
    _ = (q/x)*(3*(1/(x-1))^2+(2*M+8)*(1/(x-1))) := by
      simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
    _ ≤ (8/7:ℝ)*(3*(2/5)^2+(2*M+8)*(2/5)) := by gcongr
    _ ≤ _ := by nlinarith

end ArithmeticTopology.PronicNegativeLayerEstimates
#print axioms ArithmeticTopology.PronicNegativeLayerEstimates.left_remainder
#print axioms ArithmeticTopology.PronicNegativeLayerEstimates.right_remainder
#print axioms ArithmeticTopology.PronicNegativeLayerEstimates.nonlinear_coefficient
