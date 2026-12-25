import ArithmeticTopology.HeightTwoPhaseBounds

noncomputable section
namespace ArithmeticTopology.HeightTwoPhaseErrors
open HeightTwoPhaseDynamics HeightTwoPhaseFunctions HeightTwoPhaseBounds

theorem pi_abs_le {r x : ℝ} (hr : cubic r=0)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |pi x|≤10*(r-x)^2 := by
  rw [pi_identity hr,abs_mul,abs_of_nonneg (sq_nonneg _)]
  have he := eta_abs_lt hx0 hxr hr1
  nlinarith [mul_le_mul_of_nonneg_left he.le (sq_nonneg (r-x))]

theorem scaled_eta_difference {r x : ℝ}
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |r*eta r r-x*eta r x|≤53*(r-x) := by
  have hb := box_bounds hx0 hxr hr1
  have hdiff := eta_lipschitz hx0 hxr hr1
  have heta := (eta_abs_lt hx0 hxr hr1).le
  have heq : r*eta r r-x*eta r x =
      r*(eta r r-eta r x)+(r-x)*eta r x := by ring
  rw [heq]
  calc
    _ ≤ |r*(eta r r-eta r x)|+|(r-x)*eta r x| := abs_add _ _
    _ = r*|eta r r-eta r x|+(r-x)*|eta r x| := by
      rw [abs_mul,abs_mul,abs_of_nonneg hb.r_nonneg,abs_of_nonneg (sub_nonneg.mpr hxr)]
    _ ≤ r*(25*(r-x))+(r-x)*7 := add_le_add
      (mul_le_mul_of_nonneg_left hdiff hb.r_nonneg)
      (mul_le_mul_of_nonneg_left heta (sub_nonneg.mpr hxr))
    _ ≤ 53*(r-x) := by nlinarith [mul_nonneg (show 0≤46/25-r by linarith) (sub_nonneg.mpr hxr)]

theorem eta_slope_combination {r x : ℝ}
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |eta r x+x*etaSlope r x|≤53 := by
  have hb := box_bounds hx0 hxr hr1
  have heta := (eta_abs_lt hx0 hxr hr1).le
  have hslope := (etaSlope_abs_lt hx0 hxr hr1).le
  calc
    _ ≤ |eta r x|+|x*etaSlope r x| := abs_add _ _
    _ = |eta r x|+x*|etaSlope r x| := by rw [abs_mul,abs_of_nonneg hb.x_nonneg]
    _ ≤ 7+x*25 := add_le_add heta (mul_le_mul_of_nonneg_left hslope hb.x_nonneg)
    _ ≤ 53 := by linarith [hb.x_le]

theorem omega_error {r x : ℝ} (hr : cubic r=0)
    (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |omega x+phaseConstant r*r^3*(r-x)|≤1200*(r-x)^2 := by
  have hb := box_bounds hx0 hxr hr1
  have hdx : denom x≠0 := ne_of_gt (by linarith [hb.denom_lower])
  have hbr := box_bounds (le_trans hx0 hxr) (le_refl r) hr1
  have hdr : denom r≠0 := ne_of_gt (by linarith [hbr.denom_lower])
  have heq : omega x+phaseConstant r*r^3*(r-x) =
      2*(r-x)*(r*eta r r-x*eta r x)+(r-x)^2*(eta r x+x*etaSlope r x) := by
    rw [omega_identity hr hdx,phaseConstant_identity hr hdr]
    ring
  rw [heq]
  calc
    _ ≤ |2*(r-x)*(r*eta r r-x*eta r x)|+
        |(r-x)^2*(eta r x+x*etaSlope r x)| := abs_add _ _
    _ = 2*(r-x)*|r*eta r r-x*eta r x|+
        (r-x)^2*|eta r x+x*etaSlope r x| := by
      norm_num [abs_mul,abs_of_nonneg (sub_nonneg.mpr hxr),
        abs_of_nonneg (sq_nonneg (r-x))]
    _ ≤ 2*(r-x)*(53*(r-x))+(r-x)^2*53 := add_le_add
      (mul_le_mul_of_nonneg_left (scaled_eta_difference hx0 hxr hr1)
        (mul_nonneg (by norm_num) (sub_nonneg.mpr hxr)))
      (mul_le_mul_of_nonneg_left (eta_slope_combination hx0 hxr hr1) (sq_nonneg _))
    _ ≤ 1200*(r-x)^2 := by nlinarith [sq_nonneg (r-x)]

end ArithmeticTopology.HeightTwoPhaseErrors
