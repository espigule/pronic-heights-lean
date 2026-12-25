import ArithmeticTopology.HeightTwoPhaseErrors
import ArithmeticTopology.HeightTwoFixedBounds
import ArithmeticTopology.HeightTwoPhaseScale

noncomputable section
namespace ArithmeticTopology.HeightTwoPhaseApproximation
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseFunctions HeightTwoPhaseBounds
open HeightTwoPhaseErrors HeightTwoFixedBounds HeightTwoPhaseScale

def rawError (r x : ℝ) (m : ℕ) : ℝ :=
  30*(r-x)+r^(3*m)*(1210+30*(m:ℝ)+12*(m:ℝ)*r^3)*(r-x)^2

theorem powers_difference {r x : ℝ} (hx0 : 1≤x) (hxr : x≤r) (n : ℕ) :
    |r^n-x^n|≤(n:ℝ)*r^n*(r-x) := by
  have hx : 0≤x := by linarith
  have hr : 0≤r := le_trans hx hxr
  have hr1 : 1≤r := le_trans hx0 hxr
  have h := abs_pow_sub_pow_le r x n
  rw [abs_of_nonneg hr,abs_of_nonneg hx,max_eq_left hxr,
    abs_of_nonneg (sub_nonneg.mpr hxr)] at h
  have hp : r^(n-1)≤r^n := pow_le_pow_right₀ hr1 (Nat.sub_le n 1)
  have hh := mul_le_mul_of_nonneg_left hp (mul_nonneg (sub_nonneg.mpr hxr) (Nat.cast_nonneg n))
  nlinarith

theorem common_error {r x : ℝ} (hr : cubic r=0) (hr0 : 183/100≤r)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) (m : ℕ) :
    |x^(3*m)*(omega x+3*(m:ℝ)*pi x)+phaseConstant r*phase r x m|≤
      r^(3*m)*(1200+30*(m:ℝ)+12*(m:ℝ)*r^3)*(r-x)^2 := by
  have hx : 0≤x := by linarith
  have hrpos : 0≤r := by linarith
  have heps : 0≤r-x := sub_nonneg.mpr hxr
  have hC := phaseConstant_bounds hr0 hr1
  have hD : 0≤x^(3*m) := pow_nonneg hx _
  have hR : 0≤r^(3*m) := pow_nonneg hrpos _
  have hDR : x^(3*m)≤r^(3*m) := pow_le_pow_left₀ hx hxr _
  have hm : 0≤(m:ℝ) := Nat.cast_nonneg m
  have hpi := pi_abs_le hr hx0 hxr hr1
  have homega := omega_error hr hx0 hxr hr1
  have hpow := powers_difference (by linarith : 1≤x) hxr (3*m)
  push_cast at hpow
  have hid : x^(3*m)*(omega x+3*(m:ℝ)*pi x)+phaseConstant r*phase r x m =
      x^(3*m)*(omega x+phaseConstant r*r^3*(r-x))+
      3*(m:ℝ)*x^(3*m)*pi x+
      phaseConstant r*r^3*(r-x)*(r^(3*m)-x^(3*m)) := by
    dsimp [phase]
    rw [pow_add]
    ring
  have ht1 : |x^(3*m)*(omega x+phaseConstant r*r^3*(r-x))|≤r^(3*m)*(1200*(r-x)^2) := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul hDR homega (abs_nonneg _) hR
  have ht2 : |3*(m:ℝ)*x^(3*m)*pi x|≤3*(m:ℝ)*r^(3*m)*(10*(r-x)^2) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤3*(m:ℝ)*x^(3*m))]
    apply mul_le_mul _ hpi (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left hDR (by positivity)
  have ht3 : |phaseConstant r*r^3*(r-x)*(r^(3*m)-x^(3*m))|≤
      4*r^3*(r-x)*(3*(m:ℝ)*r^(3*m)*(r-x)) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (mul_nonneg hC.1.le (pow_nonneg hrpos _)) heps)]
    apply mul_le_mul _ hpow (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.2.le (pow_nonneg hrpos _)) heps
  rw [hid]
  have hab := abs_add (x^(3*m)*(omega x+phaseConstant r*r^3*(r-x)))
    (3*(m:ℝ)*x^(3*m)*pi x)
  have habc := abs_add
    (x^(3*m)*(omega x+phaseConstant r*r^3*(r-x))+3*(m:ℝ)*x^(3*m)*pi x)
    (phaseConstant r*r^3*(r-x)*(r^(3*m)-x^(3*m)))
  nlinarith

theorem prefix_approximation {r x : ℝ} (hr : cubic r=0) (hr0 : 183/100≤r)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) (m : ℕ) :
    let s := run x (1,1) (entryWord m)
    |s.2-(fixedV r-phaseConstant r*phase r x m)|≤rawError r x m ∧
    |s.1+s.2-(fixedP r+fixedV r-phaseConstant r*phase r x m)|≤rawError r x m := by
  have hb := box_bounds hx0 hxr hr1
  have hd : denom x≠0 := ne_of_gt (by linarith [hb.denom_lower])
  have hp := fixedP_lipschitz hx0 hxr hr1
  have hv := fixedV_lipschitz hx0 hxr hr1
  have hs := fixedS_lipschitz hx0 hxr hr1
  have hc := common_error hr hr0 hx0 hxr hr1 m
  have hpi := pi_abs_le hr hx0 hxr hr1
  have hD : 0≤x^(3*m) := pow_nonneg hb.x_nonneg _
  have hR : 0≤r^(3*m) := pow_nonneg hb.r_nonneg _
  have hDR := pow_le_pow_left₀ hb.x_nonneg hxr (3*m)
  have hpert : |x^(3*m)*pi x|≤r^(3*m)*(10*(r-x)^2) := by
    rw [abs_mul,abs_of_nonneg hD]
    exact mul_le_mul hDR hpi (abs_nonneg _) hR
  rw [abs_sub_comm] at hv hs
  dsimp only
  rw [centered_prefix hd]
  dsimp only
  constructor
  · have heq : fixedV x+x^(3*m)*(omega x+3*(m:ℝ)*pi x)-(fixedV r-phaseConstant r*phase r x m)=
        (fixedV x-fixedV r)+(x^(3*m)*(omega x+3*(m:ℝ)*pi x)+phaseConstant r*phase r x m) := by ring
    rw [heq]
    have ha := abs_add (fixedV x-fixedV r)
      (x^(3*m)*(omega x+3*(m:ℝ)*pi x)+phaseConstant r*phase r x m)
    dsimp [rawError]
    nlinarith [mul_nonneg hR (sq_nonneg (r-x))]
  · have heq : fixedP x+x^(3*m)*pi x+(fixedV x+x^(3*m)*(omega x+3*(m:ℝ)*pi x))-
        (fixedP r+fixedV r-phaseConstant r*phase r x m)=
        ((fixedP x+fixedV x)-(fixedP r+fixedV r))+x^(3*m)*pi x+
        (x^(3*m)*(omega x+3*(m:ℝ)*pi x)+phaseConstant r*phase r x m) := by ring
    rw [heq]
    have ha := abs_add ((fixedP x+fixedV x)-(fixedP r+fixedV r)) (x^(3*m)*pi x)
    have hb := abs_add (((fixedP x+fixedV x)-(fixedP r+fixedV r))+x^(3*m)*pi x)
      (x^(3*m)*(omega x+3*(m:ℝ)*pi x)+phaseConstant r*phase r x m)
    dsimp [rawError]
    nlinarith

end ArithmeticTopology.HeightTwoPhaseApproximation
