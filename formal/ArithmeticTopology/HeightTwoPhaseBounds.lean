import ArithmeticTopology.HeightTwoPhaseFunctions

noncomputable section
namespace ArithmeticTopology.HeightTwoPhaseBounds
open HeightTwoPhaseDynamics HeightTwoPhaseFunctions

structure BoxBounds (r x : ℝ) : Prop where
  x_nonneg : 0≤x
  x_le : x≤46/25
  r_nonneg : 0≤r
  hOne_nonneg : 0≤hOne r x
  hOne_le : hOne r x≤11/2
  slope_nonneg : 0≤2*x+r-1
  slope_le : 2*x+r-1≤23/5
  denom_lower : 24/5≤denom x
  denom_upper : denom x≤21/4

theorem box_bounds {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    BoxBounds r x := by
  have hx : 0≤x := by linarith
  have hr : 0≤r := by linarith
  have hxu : x≤46/25 := le_trans hxr hr1
  have hx2 : x^2≤(46/25:ℝ)^2 := pow_le_pow_left₀ hx hxu 2
  have hprod : (r-1)*x≤(46/25-1:ℝ)*(46/25) :=
    mul_le_mul (by linarith) hxu hx (by norm_num)
  have hrpoly : r^2-r≤(46/25:ℝ)^2-46/25 := by
    nlinarith [mul_nonneg (show 0≤46/25-r by linarith) (show 0≤r+46/25-1 by linarith)]
  have hlo3 : (9/5:ℝ)^3≤x^3 := pow_le_pow_left₀ (by norm_num) hx0 3
  have hhi3 : x^3≤(46/25:ℝ)^3 := pow_le_pow_left₀ hx hxu 3
  refine ⟨hx,hxu,hr,?_,?_,by linarith,by linarith,?_,?_⟩
  · dsimp [hOne]
    nlinarith [sq_nonneg x,sq_nonneg (r-9/5),
      mul_nonneg (show 0≤r-1 by linarith) hx]
  · dsimp [hOne]
    nlinarith
  · dsimp [denom]
    norm_num at hlo3
    linarith
  · dsimp [denom]
    norm_num at hhi3
    linarith

theorem eta_abs_lt {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |eta r x|<7 := by
  have hb := box_bounds hx0 hxr hr1
  have hd : 0<denom x := by linarith [hb.denom_lower]
  have hH : (hOne r x)^2≤(11/2:ℝ)^2 :=
    pow_le_pow_left₀ hb.hOne_nonneg hb.hOne_le 2
  rw [eta,abs_of_nonneg (div_nonneg (sq_nonneg _) hd.le)]
  apply (div_lt_iff₀ hd).mpr
  nlinarith [hb.denom_lower]

theorem etaSlope_abs_lt {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |etaSlope r x|<25 := by
  have hb := box_bounds hx0 hxr hr1
  have hd : 0<denom x := by linarith [hb.denom_lower]
  have hh0 := hb.hOne_nonneg
  have hs0 := hb.slope_nonneg
  let a := 2*hOne r x*(2*x+r-1)/denom x
  let b := 3*x^2*(hOne r x)^2/(denom x)^2
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hb0 : 0≤b := by dsimp [b]; positivity
  have ha : a≤11 := by
    have hp := mul_le_mul hb.hOne_le hb.slope_le hb.slope_nonneg (by norm_num : (0:ℝ)≤11/2)
    apply (div_le_iff₀ hd).mpr
    nlinarith [hb.denom_lower]
  have hb1 : b≤14 := by
    have hx2 := pow_le_pow_left₀ hb.x_nonneg hb.x_le 2
    have hh2 := pow_le_pow_left₀ hb.hOne_nonneg hb.hOne_le 2
    have hd2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤24/5) hb.denom_lower 2
    have hp := mul_le_mul hx2 hh2 (sq_nonneg _) (sq_nonneg (46/25:ℝ))
    apply (div_le_iff₀ (pow_pos hd 2)).mpr
    nlinarith
  have he : etaSlope r x=a-b := by
    dsimp [etaSlope,a,b]
    field_simp [ne_of_gt hd]
    ring
  rw [he,abs_lt]
  constructor <;> linarith

theorem eta_lipschitz {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |eta r r-eta r x|≤25*(r-x) := by
  have hx := box_bounds hx0 hxr hr1
  have hr := box_bounds (le_trans hx0 hxr) (le_refl r) hr1
  have hdx : 0<denom x := by linarith [hx.denom_lower]
  have hdr : 0<denom r := by linarith [hr.denom_lower]
  let a := (x+2*r-1)*(hOne r r+hOne r x)/denom r
  let b := (hOne r x)^2*(r^2+r*x+x^2)/(denom r*denom x)
  have hf0 : 0≤x+2*r-1 := by linarith [hx.x_nonneg,hx.r_nonneg]
  have hf1 : x+2*r-1≤23/5 := by linarith [hx.x_le]
  have hh0 : 0≤hOne r r+hOne r x := add_nonneg hr.hOne_nonneg hx.hOne_nonneg
  have hh1 : hOne r r+hOne r x≤11 := by linarith [hr.hOne_le,hx.hOne_le]
  have ha0 : 0≤a := div_nonneg (mul_nonneg hf0 hh0) hdr.le
  have ha1 : a≤11 := by
    have hp := mul_le_mul hf1 hh1 hh0 (by norm_num : (0:ℝ)≤23/5)
    apply (div_le_iff₀ hdr).mpr
    nlinarith [hr.denom_lower]
  have hq0 : 0≤r^2+r*x+x^2 := add_nonneg (add_nonneg (sq_nonneg r) (mul_nonneg hx.r_nonneg hx.x_nonneg)) (sq_nonneg x)
  have hq1 : r^2+r*x+x^2≤3*(46/25:ℝ)^2 := by
    have hr2 := pow_le_pow_left₀ hx.r_nonneg hr1 2
    have hx2 := pow_le_pow_left₀ hx.x_nonneg hx.x_le 2
    have hrx := mul_le_mul hr1 hx.x_le hx.x_nonneg (by norm_num : (0:ℝ)≤46/25)
    nlinarith
  have hb0 : 0≤b := div_nonneg (mul_nonneg (sq_nonneg _) hq0) (mul_pos hdr hdx).le
  have hb1 : b≤14 := by
    have hh2 := pow_le_pow_left₀ hx.hOne_nonneg hx.hOne_le 2
    have hp := mul_le_mul hh2 hq1 hq0 (sq_nonneg (11/2:ℝ))
    have hd := mul_le_mul hr.denom_lower hx.denom_lower (by norm_num : (0:ℝ)≤24/5) hdr.le
    apply (div_le_iff₀ (mul_pos hdr hdx)).mpr
    nlinarith
  have hid : eta r r-eta r x=(r-x)*(a-b) := by
    dsimp [eta,a,b]
    field_simp [ne_of_gt hdx,ne_of_gt hdr]
    dsimp [hOne,denom]
    ring
  rw [hid,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxr)]
  have hab : |a-b|≤25 := by rw [abs_le]; constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hxr)]

end ArithmeticTopology.HeightTwoPhaseBounds
