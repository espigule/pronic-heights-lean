import ArithmeticTopology.HeightTwoPhaseBounds

noncomputable section
namespace ArithmeticTopology.HeightTwoFixedBounds
open HeightTwoPhaseDynamics HeightTwoPhaseFunctions HeightTwoPhaseBounds

def quad (r x : ℝ) := r^2+r*x+x^2
def numP (x : ℝ) := x^2+x+2
def numV (x : ℝ) := x^4+4*x^3+3*x^2+2*x+2
def numVDiff (r x : ℝ) := r^3+r^2*x+r*x^2+x^3+4*quad r x+3*(r+x)+2

theorem polynomial_bounds {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    0≤quad r x ∧ quad r x≤11 ∧
    0≤numP x ∧ numP x≤15/2 ∧
    0≤numV x ∧ numV x≤54 ∧
    0≤numVDiff r x ∧ numVDiff r x≤80 := by
  have hb := box_bounds hx0 hxr hr1
  have hx := hb.x_nonneg
  have hr := hb.r_nonneg
  have hx1 := hb.x_le
  have hx2 := pow_le_pow_left₀ hx hx1 2
  have hx3 := pow_le_pow_left₀ hx hx1 3
  have hx4 := pow_le_pow_left₀ hx hx1 4
  have hr2 := pow_le_pow_left₀ hr hr1 2
  have hr3 := pow_le_pow_left₀ hr hr1 3
  have hrx := mul_le_mul hr1 hx1 hx (by norm_num : (0:ℝ)≤46/25)
  have hr2x := mul_le_mul hr2 hx1 hx (sq_nonneg (46/25:ℝ))
  have hrx2 := mul_le_mul hr1 hx2 (sq_nonneg x) (by norm_num : (0:ℝ)≤46/25)
  refine ⟨by dsimp [quad]; positivity,?_,by dsimp [numP]; positivity,?_,
    by dsimp [numV]; positivity,?_,by dsimp [numVDiff,quad]; positivity,?_⟩
  · dsimp [quad]; nlinarith
  · dsimp [numP]; nlinarith
  · dsimp [numV]; nlinarith
  · dsimp [numVDiff,quad]; nlinarith

theorem fixedP_lipschitz {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |fixedP r-fixedP x|≤5*(r-x) := by
  have hx := box_bounds hx0 hxr hr1
  have hr := box_bounds (le_trans hx0 hxr) (le_refl r) hr1
  have hdx : 0<denom x := by linarith [hx.denom_lower]
  have hdr : 0<denom r := by linarith [hr.denom_lower]
  obtain ⟨hq0,hq1,hp0,hp1,_,_,_,_⟩ := polynomial_bounds hx0 hxr hr1
  let a := (r+x+1)/denom r
  let b := numP x*quad r x/(denom r*denom x)
  have hf0 : 0≤r+x+1 := by linarith [hx.x_nonneg,hx.r_nonneg]
  have hf1 : r+x+1≤5 := by linarith [hx.x_le]
  have ha0 : 0≤a := div_nonneg hf0 hdr.le
  have ha1 : a≤2 := by apply (div_le_iff₀ hdr).mpr; linarith [hr.denom_lower]
  have hb0 : 0≤b := div_nonneg (mul_nonneg hp0 hq0) (mul_pos hdr hdx).le
  have hb1 : b≤4 := by
    have hpq := mul_le_mul hp1 hq1 hq0 (by norm_num : (0:ℝ)≤15/2)
    have hd := mul_le_mul hr.denom_lower hx.denom_lower (by norm_num : (0:ℝ)≤24/5) hdr.le
    apply (div_le_iff₀ (mul_pos hdr hdx)).mpr
    nlinarith
  have hid : fixedP r-fixedP x=(r-x)*(b-a) := by
    dsimp [fixedP,a,b,numP,quad]
    field_simp [ne_of_gt hdx,ne_of_gt hdr]
    dsimp [denom]
    ring
  rw [hid,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxr)]
  have hab : |b-a|≤5 := by rw [abs_le]; constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hxr)]

theorem fixedV_lipschitz {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |fixedV r-fixedV x|≤12*(r-x) := by
  have hx := box_bounds hx0 hxr hr1
  have hr := box_bounds (le_trans hx0 hxr) (le_refl r) hr1
  have hdx : 0<denom x := by linarith [hx.denom_lower]
  have hdr : 0<denom r := by linarith [hr.denom_lower]
  obtain ⟨hq0,hq1,_,_,hn0,hn1,hk0,hk1⟩ := polynomial_bounds hx0 hxr hr1
  let a := numVDiff r x/(denom r)^2
  let b := numV x*quad r x*(denom r+denom x)/((denom r)^2*(denom x)^2)
  have hd2r := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤24/5) hr.denom_lower 2
  have hd2x := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤24/5) hx.denom_lower 2
  have ha0 : 0≤a := div_nonneg hk0 (sq_nonneg _)
  have ha1 : a≤4 := by apply (div_le_iff₀ (pow_pos hdr 2)).mpr; nlinarith
  have hs0 : 0≤denom r+denom x := by positivity
  have hs1 : denom r+denom x≤21/2 := by linarith [hr.denom_upper,hx.denom_upper]
  have hb0 : 0≤b := div_nonneg (mul_nonneg (mul_nonneg hn0 hq0) hs0) (by positivity)
  have hb1 : b≤12 := by
    have hnq := mul_le_mul hn1 hq1 hq0 (by norm_num : (0:ℝ)≤54)
    have hnum := mul_le_mul hnq hs1 hs0 (by norm_num : (0:ℝ)≤54*11)
    have hden := mul_le_mul hd2r hd2x (sq_nonneg (24/5:ℝ)) (sq_nonneg (denom r))
    apply (div_le_iff₀ (mul_pos (pow_pos hdr 2) (pow_pos hdx 2))).mpr
    nlinarith
  have hid : fixedV r-fixedV x=(r-x)*(a-b) := by
    dsimp [fixedV,a,b,numV,numVDiff,quad]
    field_simp [ne_of_gt hdx,ne_of_gt hdr]
    dsimp [denom]
    ring
  rw [hid,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxr)]
  have hab : |a-b|≤12 := by rw [abs_le]; constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hxr)]

theorem fixedS_lipschitz {r x : ℝ} (hx0 : 9/5≤x) (hxr : x≤r) (hr1 : r≤46/25) :
    |(fixedP r+fixedV r)-(fixedP x+fixedV x)|≤30*(r-x) := by
  have hp := fixedP_lipschitz hx0 hxr hr1
  have hv := fixedV_lipschitz hx0 hxr hr1
  have he : (fixedP r+fixedV r)-(fixedP x+fixedV x)=
      (fixedP r-fixedP x)+(fixedV r-fixedV x) := by ring
  rw [he]
  have hab := abs_add (fixedP r-fixedP x) (fixedV r-fixedV x)
  linarith

end ArithmeticTopology.HeightTwoFixedBounds
