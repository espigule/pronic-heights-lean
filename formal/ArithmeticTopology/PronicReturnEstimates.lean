import ArithmeticTopology.CentralWords

noncomputable section
namespace ArithmeticTopology.PronicReturnEstimates
set_option maxHeartbeats 1000000

private theorem product_bounds {A g : ℝ} (hA0 : 0≤A) (hA1 : A≤1/2)
    (hg0 : 0≤g) (hg1 : g≤34/195) : 0≤A*g ∧ A*g≤17/195 := by
  refine ⟨mul_nonneg hA0 hg0,?_⟩
  have hh := mul_le_mul hA1 hg1 hg0 (by norm_num : (0:ℝ)≤1/2)
  norm_num at hh
  exact hh

private theorem quadratic_bounds {r δ v g : ℝ} (hr : 13/2≤r)
    (hd0 : 0≤δ) (hd1 : δ≤1/2) (hv0 : 0≤v) (hv1 : v≤2*δ)
    (hg0 : 0≤g) (hg1 : g≤34/195) :
    0≤v^2/r ∧ v^2/r≤4*δ/13 ∧
    -136*δ/195≤v^2*(2*r-1)/r^2-2*v*g ∧
    v^2*(2*r-1)/r^2-2*v*g≤8*δ/13 := by
  have hr0 : 0<r := by linarith
  have hi : 1/r≤2/13 := (div_le_div_iff₀ hr0 (by norm_num)).mpr (by linarith)
  have hv2 : v^2≤2*δ := by nlinarith only [hv0,hv1,hd0,hd1]
  have hp : v^2/r≤4*δ/13 := by
    have hh := mul_le_mul hv2 hi (by positivity : 0≤1/r) (by positivity : 0≤2*δ)
    convert hh using 1 <;> ring
  have hvg : 2*v*g≤136*δ/195 := by
    have hh := mul_le_mul hv1 hg1 hg0 (by positivity : 0≤2*δ)
    nlinarith only [hh]
  have hvg0 : 0≤2*v*g := by positivity
  have hq0 : 0≤v^2*(2*r-1)/r^2 := by
    have hh : 0≤2*r-1 := by linarith
    positivity
  have hq1 : v^2*(2*r-1)/r^2≤2*(v^2/r) := by
    apply (div_le_iff₀ (sq_pos_of_pos hr0)).mpr
    have hid : 2*(v^2/r)*r^2=2*v^2*r := by field_simp; ring
    rw [hid]
    nlinarith only [sq_nonneg v]
  exact ⟨by positivity,hp,by linarith,by linarith⟩

private theorem fixed_bounds {δ B J I T k : ℝ}
    (hd : 0≤δ) (hB0 : 0≤B) (hB1 : B≤16/13)
    (hJ0 : 0≤J) (hJ1 : J≤27/91) (hI0 : 0≤I) (hI1 : I≤2/91)
    (hT0 : -(2:ℝ)/3≤T) (hT1 : T≤0) (hk0 : 0≤k) (hk1 : k≤2*δ*I) :
    -3*δ/5≤δ*(-B*J+1/2+T-T*I)+k ∧
    δ*(-B*J+1/2+T-T*I)+k≤3*δ/5 := by
  have hBJ0 : 0≤B*J := mul_nonneg hB0 hJ0
  have hBJ1 : B*J≤432/1183 := by
    have hh := mul_le_mul hB1 hJ1 hJ0 (by norm_num : (0:ℝ)≤16/13)
    norm_num at hh
    exact hh
  have hTI0 : 0≤-T*I := mul_nonneg (by linarith) hI0
  have hTI1 : -T*I≤4/273 := by
    have hh := mul_le_mul (show -T≤2/3 by linarith) hI1 hI0 (by norm_num : (0:ℝ)≤2/3)
    norm_num at hh
    nlinarith only [hh]
  have hfl : -(3:ℝ)/5≤-B*J+1/2+T-T*I := by linarith
  have hfu : -B*J+1/2+T-T*I≤1/2+4/273 := by linarith
  have hlo := mul_le_mul_of_nonneg_left hfl hd
  have hhi := mul_le_mul_of_nonneg_left hfu hd
  have hki := mul_le_mul_of_nonneg_left hI1 (show 0≤2*δ by positivity)
  constructor <;> nlinarith only [hlo,hhi,hk0,hk1,hki,hd]

private theorem scale_bounds {δ m u T A g L : ℝ}
    (hd : 0≤δ) (hm : 4≤m) (hu0 : 0≤u) (hu1 : u≤15/13)
    (hT0 : -(2:ℝ)/3≤T) (hT1 : T≤0)
    (hA0 : 0≤A) (hA1 : A≤1/2) (hg0 : 0≤g) (hg1 : g≤34/195)
    (hL0 : -m≤L) (hL1 : L≤0) :
    -(167*m-150)*δ/195≤δ*((m-1)*u*T+A*g*L) ∧
    δ*((m-1)*u*T+A*g*L)≤0 := by
  obtain ⟨hag0,hag1⟩ := product_bounds hA0 hA1 hg0 hg1
  have hut0 : u*T≤0 := mul_nonpos_of_nonneg_of_nonpos hu0 hT1
  have hut1 : -(10:ℝ)/13≤u*T := by
    have hh := mul_le_mul hu1 (show -T≤2/3 by linarith) (by linarith : 0≤-T)
      (by norm_num : (0:ℝ)≤15/13)
    nlinarith only [hh]
  have hmut0 : (m-1)*(u*T)≤0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hut0
  have hmut1 := mul_le_mul_of_nonneg_left hut1 (show 0≤m-1 by linarith)
  have hgal0 : A*g*L≤0 := mul_nonpos_of_nonneg_of_nonpos hag0 hL1
  have hgal1 : -17*m/195≤A*g*L := by
    have hh := mul_le_mul hag1 (show -L≤m by linarith) (by linarith : 0≤-L)
      (by norm_num : (0:ℝ)≤17/195)
    nlinarith only [hh]
  have hlo : -(167*m-150)/195≤(m-1)*u*T+A*g*L := by
    nlinarith only [hmut1,hgal1]
  have hhi : (m-1)*u*T+A*g*L≤0 := by nlinarith only [hmut0,hgal0]
  have he := mul_le_mul_of_nonneg_left hlo hd
  exact ⟨by nlinarith only [he],mul_nonpos_of_nonneg_of_nonpos hd hhi⟩

theorem scalar_errors {r δ v A g B J I T k m u L : ℝ}
    (hr : 13/2≤r) (hd0 : 0≤δ) (hd1 : δ≤1/2)
    (hv0 : 0≤v) (hv1 : v≤2*δ) (hA0 : 0≤A) (hA1 : A≤1/2)
    (hg0 : 0≤g) (hg1 : g≤34/195)
    (hB0 : 0≤B) (hB1 : B≤16/13) (hJ0 : 0≤J) (hJ1 : J≤27/91)
    (hI0 : 0≤I) (hI1 : I≤2/91) (hT0 : -(2:ℝ)/3≤T) (hT1 : T≤0)
    (hk0 : 0≤k) (hk1 : k≤2*δ*I) (hm : 4≤m) (hu0 : 0≤u) (hu1 : u≤15/13)
    (hL0 : -m≤L) (hL1 : L≤0) :
    let EP := δ*(B+1/4)+v^2/r-δ*A*g;
    let EV := δ*(-B*J+1/2+T-T*I)+k+v^2*(2*r-1)/r^2-2*v*g+
      δ*((m-1)*u*T+A*g*L);
    |EV|≤m*δ ∧ |EP+EV|≤m*δ := by
  obtain ⟨hAg0,hAg1⟩ := product_bounds hA0 hA1 hg0 hg1
  obtain ⟨hQ0,hQ1,hQl,hQu⟩ := quadratic_bounds hr hd0 hd1 hv0 hv1 hg0 hg1
  obtain ⟨hFl,hFu⟩ := fixed_bounds hd0 hB0 hB1 hJ0 hJ1 hI0 hI1 hT0 hT1 hk0 hk1
  obtain ⟨hMl,hMu⟩ := scale_bounds hd0 hm hu0 hu1 hT0 hT1 hA0 hA1 hg0 hg1 hL0 hL1
  have hAG := mul_le_mul_of_nonneg_left hAg1 hd0
  have hAG0 := mul_nonneg hd0 hAg0
  have hB := mul_le_mul_of_nonneg_left hB1 hd0
  have hBz := mul_nonneg hd0 hB0
  have hP0 : 0≤δ*(B+1/4)+v^2/r-δ*A*g := by nlinarith only [hBz,hQ0,hAG,hd0]
  have hP1 : δ*(B+1/4)+v^2/r-δ*A*g≤2*δ := by nlinarith only [hB,hQ1,hAG0,hd0]
  have hmd := mul_le_mul_of_nonneg_right hm hd0
  dsimp only
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [hP0,hP1,hFl,hFu,hQl,hQu,hMl,hMu,hmd,hd0]

end ArithmeticTopology.PronicReturnEstimates
#print axioms ArithmeticTopology.PronicReturnEstimates.scalar_errors
