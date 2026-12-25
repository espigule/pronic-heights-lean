import ArithmeticTopology.PronicNegativeCoordinates
import ArithmeticTopology.PronicNegativeLayerDrift
import ArithmeticTopology.PronicLowFixedDrift

/-! True nonlinear errors for the two negative fixed offsets. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace ArithmeticTopology.PronicNegativeRemainders
open PronicOuterWords PronicNegativeCoordinates PronicNegativeLayerEstimates
open PronicNegativeLayerDrift

theorem left_errors {q : ℤ} {x : ℝ} {m k : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hk : k≤2)
    (hs : 0≤leftPhase q x m) (hz : x^(m-k)*leftPhase q x m≤2*(q:ℝ)) :
    let s := leftPhase q x m
    let u := ((q:ℝ)-x)*x^(m-k-1)/2
    |u*((1+s)/(x-1)^2+((k:ℝ)-(2*(m:ℝ)-k-2)*s)/(x-1))-layer x k k|≤
      2*(m:ℝ)*((q:ℝ)-x) ∧
    |u*((1+s)/(x-1)^2+((k:ℝ)-1-(2*(m:ℝ)-k-1)*s)/(x-1))-layer x k ((k:ℝ)-1)|≤
      2*(m:ℝ)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hd : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hkR : (k:ℝ)≤2 := by exact_mod_cast hk
  have hk0 : (0:ℝ)≤k := Nat.cast_nonneg k
  have hhalf := PronicLowFixedDrift.phase_half hqR hx (p:=m-k) (by omega) hs hz
  let u := ((q:ℝ)-x)*x^(m-k-1)/2
  have hu : u=(1-leftPhase q x m)*(1/(4*x^k)) := by
    rw [show u=((q:ℝ)-x)*x^(m-k-1)/2 from rfl,left_weight q hx0.ne' m k (by omega)]
    ring
  have he : x^(m-k)=x^(m-k-1)*x := by rw [←pow_succ]; congr 1; omega
  have huv : u*leftPhase q x m=((q:ℝ)-x)*(x^(m-k)*leftPhase q x m)/(2*x) := by
    dsimp [u]; rw [he]; field_simp; ring
  have hb := nonlinear_coefficient hqR hx hmR
  have hbound : (u*leftPhase q x m)*(3/(x-1)^2+(2*(m:ℝ)+8)/(x-1))≤
      2*(m:ℝ)*((q:ℝ)-x) := by
    rw [huv]
    calc
      _ ≤ (((q:ℝ)-x)*(2*(q:ℝ))/(2*x))*(3/(x-1)^2+(2*(m:ℝ)+8)/(x-1)) := by gcongr
      _ = ((q:ℝ)-x)*((q:ℝ)/x*(3/(x-1)^2+(2*(m:ℝ)+8)/(x-1))) := by ring
      _ ≤ ((q:ℝ)-x)*(2*m) := mul_le_mul_of_nonneg_left hb hd
      _ = _ := by ring
  have hV := left_remainder (by positivity : 0≤1/(4*x^k)) hu hs hhalf hr hmR
    (show |-(k:ℝ)|≤2 by simpa only [abs_neg,abs_of_nonneg hk0] using hkR)
  have hS := left_remainder (by positivity : 0≤1/(4*x^k)) hu hs hhalf hr hmR
    (show |1-(k:ℝ)|≤2 by apply abs_le.mpr; constructor <;> linarith)
  dsimp only
  constructor
  · convert le_trans hV hbound using 1
    dsimp [layer,u]
    congr 1
    ring
  · convert le_trans hS hbound using 1
    dsimp [layer,u]
    congr 1
    ring

theorem right_errors {q : ℤ} {x : ℝ} {m k : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hk : k≤2)
    (ht : 0≤rightPhase q x m) (hz : x^(m-k+1)*rightPhase q x m≤2*(q:ℝ)) :
    let t := rightPhase q x m
    let u := ((q:ℝ)-x)*x^(m-k)/2
    |u*((1-t)/(x-1)^2+((k:ℝ)+(2*(m:ℝ)-k)*t)/(x-1))-layer x k k|≤
      2*(m:ℝ)*((q:ℝ)-x) ∧
    |u*((1-t)/(x-1)^2+((k:ℝ)-1+(2*(m:ℝ)-k+1)*t)/(x-1))-layer x k ((k:ℝ)-1)|≤
      2*(m:ℝ)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hd : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hkR : (k:ℝ)≤2 := by exact_mod_cast hk
  have hk0 : (0:ℝ)≤k := Nat.cast_nonneg k
  let u := ((q:ℝ)-x)*x^(m-k)/2
  have hu : u=(1+rightPhase q x m)*(1/(4*x^k)) := by
    rw [show u=((q:ℝ)-x)*x^(m-k)/2 from rfl,right_weight q hx0.ne' m k (by omega)]
    ring
  have huv : u*rightPhase q x m=((q:ℝ)-x)*(x^(m-k+1)*rightPhase q x m)/(2*x) := by
    dsimp [u]; rw [pow_succ]; field_simp; ring
  have hb := nonlinear_coefficient hqR hx hmR
  have hbound : (u*rightPhase q x m)*(3/(x-1)^2+(2*(m:ℝ)+8)/(x-1))≤
      2*(m:ℝ)*((q:ℝ)-x) := by
    rw [huv]
    calc
      _ ≤ (((q:ℝ)-x)*(2*(q:ℝ))/(2*x))*(3/(x-1)^2+(2*(m:ℝ)+8)/(x-1)) := by gcongr
      _ = ((q:ℝ)-x)*((q:ℝ)/x*(3/(x-1)^2+(2*(m:ℝ)+8)/(x-1))) := by ring
      _ ≤ ((q:ℝ)-x)*(2*m) := mul_le_mul_of_nonneg_left hb hd
      _ = _ := by ring
  have hV := right_remainder (by positivity : 0≤1/(4*x^k)) hu ht hr hmR
    (show |-(k:ℝ)|≤2 by simpa only [abs_neg,abs_of_nonneg hk0] using hkR)
  have hS := right_remainder (by positivity : 0≤1/(4*x^k)) hu ht hr hmR
    (show |1-(k:ℝ)|≤2 by apply abs_le.mpr; constructor <;> linarith)
  dsimp only
  constructor
  · convert le_trans hV hbound using 1
    dsimp [layer,u]
    congr 1
    ring
  · convert le_trans hS hbound using 1
    dsimp [layer,u]
    congr 1
    ring

end ArithmeticTopology.PronicNegativeRemainders
#print axioms ArithmeticTopology.PronicNegativeRemainders.left_errors
#print axioms ArithmeticTopology.PronicNegativeRemainders.right_errors
