import ArithmeticTopology.PronicFixedCoordinates
import ArithmeticTopology.PronicFixedNonlinear
import ArithmeticTopology.PronicLowFixedDrift

/-! Corrected nonlinear bounds for the actual fixed-word coordinates. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicLowFixedRemainders
open PronicFixedCoordinates PronicFixedNonlinear PronicLowFixedNumerics
open PronicLowFixedDrift
open PronicFixedLayerDrift PronicOuterWords

/-- The genuine left fixed layers have nonlinear error at most
m delta, in both trace coordinates. -/
theorem left_errors {q : ℤ} {x : ℝ} {m i : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hi : i≤1)
    (hs : 0≤leftPhase q x m) (hz : x^(m+i)*leftPhase q x m≤5*(q:ℝ)/4) :
    let s := leftPhase q x m
    let u := ((q:ℝ)-x)*x^(m+i-1)/2
    |u*((1+s)/(x-1)^2+(-(i:ℝ)-(2*(m:ℝ)+i-2)*s)/(x-1))-layerV i x|≤
      (m:ℝ)*((q:ℝ)-x) ∧
    |u*((1+s)/(x-1)^2+(-(i:ℝ)-1-(2*(m:ℝ)+i-1)*s)/(x-1))-layerS i x|≤
      (m:ℝ)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)≤q := by linarith
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hδ : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hiR : (i:ℝ)≤1 := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hhalf : leftPhase q x m≤1/2 := PronicLowFixedDrift.phase_half (p:=m+i) hqR hx (by omega) hs (by linarith)
  let u := ((q:ℝ)-x)*x^(m+i-1)/2
  have hu : u=(1-leftPhase q x m)*(x^i/4) := left_weight q x m i (by omega)
  have hpow : x^(m+i)=x^(m+i-1)*x := by rw [←pow_succ]; congr 1; omega
  have huv : u*leftPhase q x m=((q:ℝ)-x)*(x^(m+i)*leftPhase q x m)/(2*x) := by
    dsimp [u]
    rw [hpow]
    field_simp
    ring
  have hb := (nonlinear_coefficients hqR hx hmR).1
  have hbound : (u*leftPhase q x m)*(3/(x-1)^2+(2*(m:ℝ)+4)/(x-1))≤
      (m:ℝ)*((q:ℝ)-x) := by
    rw [huv]
    calc
      _ ≤ (((q:ℝ)-x)*(5*(q:ℝ)/4)/(2*x))*(3/(x-1)^2+(2*(m:ℝ)+4)/(x-1)) := by gcongr
      _ = ((q:ℝ)-x)*((5*(q:ℝ))/(8*x)*(3/(x-1)^2+(2*(m:ℝ)+4)/(x-1))) := by ring
      _ ≤ ((q:ℝ)-x)*(m:ℝ) := mul_le_mul_of_nonneg_left hb hδ
      _ = _ := by ring
  have hV := left_remainder (by positivity : 0≤x^i/4) hu hs hhalf hr (by linarith : (4:ℝ)≤m) hi0 (by linarith)
  have hS := left_remainder (by positivity : 0≤x^i/4) hu hs hhalf hr (by linarith : (4:ℝ)≤m)
    (show 0≤(i:ℝ)+1 by positivity) (by linarith)
  obtain ⟨lV,lS⟩ := layer_formulas hi (ne_of_gt hr)
  dsimp only
  constructor
  · rw [lV] at hV
    exact le_trans hV hbound
  · rw [lS] at hS
    convert le_trans hS hbound using 1
    congr 1
    ring

/-- The genuine right fixed layers satisfy the corrected bound, using the
exact cancellation t/(1+t)<=1/3 rather than an extra factor1/x. -/
theorem right_errors {q : ℤ} {x : ℝ} {m i : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hi : i≤1)
    (ht : 0≤rightPhase q x m) (hz : x^(m+i+1)*rightPhase q x m≤2*(q:ℝ)) :
    let t := rightPhase q x m
    let u := ((q:ℝ)-x)*x^(m+i)/2
    |u*((1-t)/(x-1)^2+(-(i:ℝ)+(2*(m:ℝ)+i)*t)/(x-1))-layerV i x|≤
      (m:ℝ)*((q:ℝ)-x) ∧
    |u*((1-t)/(x-1)^2+(-(i:ℝ)-1+(2*(m:ℝ)+i+1)*t)/(x-1))-layerS i x|≤
      (m:ℝ)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hδ : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hiR : (i:ℝ)≤1 := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hhalf : rightPhase q x m≤1/2 := PronicLowFixedDrift.phase_half hqR hx (by omega) ht hz
  let u := ((q:ℝ)-x)*x^(m+i)/2
  have hu : u=(1+rightPhase q x m)*(x^i/4) := right_weight q x m i
  have huv : u*rightPhase q x m=((q:ℝ)-x)*(x^(m+i+1)*rightPhase q x m)/(2*x) := by
    dsimp [u]
    rw [pow_succ]
    field_simp
    ring
  have hb := (nonlinear_coefficients hqR hx hmR).2
  have hbound : (u*rightPhase q x m)*(1/(3*(x-1)^2)+(2*(m:ℝ)+2/3)/(x-1))≤
      (m:ℝ)*((q:ℝ)-x) := by
    rw [huv]
    calc
      _ ≤ (((q:ℝ)-x)*(2*(q:ℝ))/(2*x))*(1/(3*(x-1)^2)+(2*(m:ℝ)+2/3)/(x-1)) := by gcongr
      _ = ((q:ℝ)-x)*((q:ℝ)/x*(1/(3*(x-1)^2)+(2*(m:ℝ)+2/3)/(x-1))) := by ring
      _ ≤ ((q:ℝ)-x)*(m:ℝ) := mul_le_mul_of_nonneg_left hb hδ
      _ = _ := by ring
  have hV := right_remainder (by positivity : 0≤x^i/4) hu ht hhalf hr
    (show 0≤(m:ℝ) by positivity) hi0 (by linarith)
  have hS := right_remainder (by positivity : 0≤x^i/4) hu ht hhalf hr
    (show 0≤(m:ℝ) by positivity) (show 0≤(i:ℝ)+1 by positivity) (by linarith)
  obtain ⟨lV,lS⟩ := layer_formulas hi (ne_of_gt hr)
  dsimp only
  constructor
  · rw [lV] at hV
    exact le_trans hV hbound
  · rw [lS] at hS
    convert le_trans hS hbound using 1
    congr 1
    ring

end ArithmeticTopology.PronicLowFixedRemainders
#print axioms ArithmeticTopology.PronicLowFixedRemainders.left_errors
#print axioms ArithmeticTopology.PronicLowFixedRemainders.right_errors
