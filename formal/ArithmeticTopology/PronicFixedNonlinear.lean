import ArithmeticTopology.PronicFixedNumerics

/-! Exact corrected nonlinear remainder bounds for the fixed offsets. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicFixedNonlinear

/-- Both left coordinates are covered by k=i and k=i+1, with i=0 or1. -/
theorem left_remainder {u u0 s r M k : ℝ} (hu0 : 0≤u0)
    (hu : u=(1-s)*u0) (hs : 0≤s) (hsu : s≤1/2) (hr : 0<r)
    (hM : 4≤M) (hk0 : 0≤k) (hk2 : k≤2) :
    |u*((1+s)/r^2+(-k-(2*M+k-2)*s)/r)-u0*(1/r^2-k/r)|≤
      u*s*(3/r^2+(2*M+4)/r) := by
  have hu0' : 0≤u := by rw [hu]; exact mul_nonneg (by linarith) hu0
  have hus : 0≤u*s := mul_nonneg hu0' hs
  have hK : 0≤2*M+k-2 := by linarith
  have hdiff : u0*s≤2*(u*s) := by
    rw [hu]
    nlinarith [mul_nonneg hu0 (mul_nonneg hs (show 0≤1-2*s by linarith))]
  have hc0 : |1/r^2-k/r|≤1/r^2+k/r := by
    calc
      _ ≤ |1/r^2|+|k/r| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have hc1 : |1/r^2-(2*M+k-2)/r|≤1/r^2+(2*M+k-2)/r := by
    calc
      _ ≤ |1/r^2|+|(2*M+k-2)/r| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
  have hid : u*((1+s)/r^2+(-k-(2*M+k-2)*s)/r)-u0*(1/r^2-k/r)=
      -(u0*s)*(1/r^2-k/r)+(u*s)*(1/r^2-(2*M+k-2)/r) := by rw [hu]; ring
  rw [hid]
  calc
    _ ≤ |-(u0*s)*(1/r^2-k/r)|+|(u*s)*(1/r^2-(2*M+k-2)/r)| := abs_add _ _
    _ = (u0*s)*|1/r^2-k/r|+(u*s)*|1/r^2-(2*M+k-2)/r| := by
      rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hu0 hs),abs_of_nonneg hus]
    _ ≤ (u0*s)*(1/r^2+k/r)+(u*s)*(1/r^2+(2*M+k-2)/r) := by gcongr
    _ ≤ (2*(u*s))*(1/r^2+k/r)+(u*s)*(1/r^2+(2*M+k-2)/r) := by gcongr
    _ = (u*s)*(3/r^2+(2*M+3*k-2)/r) := by ring
    _ ≤ _ := by gcongr; linarith

/-- The cancellation in the right coordinate removes the erroneous extra
factor1/x from the earlier informal subestimate. -/
theorem right_remainder {u u0 t r M k : ℝ} (hu0 : 0≤u0)
    (hu : u=(1+t)*u0) (ht : 0≤t) (htu : t≤1/2) (hr : 0<r)
    (hM : 0≤M) (hk0 : 0≤k) (hk2 : k≤2) :
    |u*((1-t)/r^2+(-k+(2*M+k)*t)/r)-u0*(1/r^2-k/r)|≤
      u*t*(1/(3*r^2)+(2*M+2/3)/r) := by
  have hu0' : 0≤u := by rw [hu]; positivity
  have hut : 0≤u*t := mul_nonneg hu0' ht
  have hsmall : u0*t^2≤(u*t)/3 := by
    rw [hu]
    nlinarith [mul_nonneg hu0 (mul_nonneg ht (show 0≤1-2*t by linarith))]
  have hid : u*((1-t)/r^2+(-k+(2*M+k)*t)/r)-u0*(1/r^2-k/r)=
      -(u0*t^2)/r^2+(2*M*(u*t)+k*(u0*t^2))/r := by rw [hu]; ring
  rw [hid]
  calc
    _ ≤ |-(u0*t^2)/r^2|+|(2*M*(u*t)+k*(u0*t^2))/r| := abs_add _ _
    _ = (u0*t^2)/r^2+(2*M*(u*t)+k*(u0*t^2))/r := by
      rw [neg_div,abs_neg,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    _ ≤ ((u*t)/3)/r^2+(2*M*(u*t)+2*((u*t)/3))/r := by gcongr
    _ = _ := by ring

end ArithmeticTopology.PronicFixedNonlinear
#print axioms ArithmeticTopology.PronicFixedNonlinear.left_remainder
#print axioms ArithmeticTopology.PronicFixedNonlinear.right_remainder
