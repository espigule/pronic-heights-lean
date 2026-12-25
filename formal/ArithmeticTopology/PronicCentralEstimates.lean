import ArithmeticTopology.CentralWords

/-! Direct finite-parameter estimates for the central P-state. -/
noncomputable section
namespace ArithmeticTopology.PronicCentralEstimates
set_option maxHeartbeats 1000000

theorem scalar_errors {a r η T m : ℝ} (ha : 7≤a)
    (hrlo : a-1/2≤r) (hrhi : r≤a) (hη0 : 0≤η) (hη1 : η≤1/4)
    (hη : (r+1)*η≤a-r) (hT0 : -(1:ℝ)/2≤T) (hT1 : T≤0) (hm : 0≤m) :
    let δ := a-r;
    let C := (a-1+1/(4*a))/r;
    let J := C*(1/a+1/r)-T/(a*r);
    let t := (r+1)*η/r;
    -δ≤-δ*C+t*η ∧ -δ*C+t*η≤0 ∧
      -m*δ/13≤δ*J+t-t^2+m*δ*T/r ∧ δ*J+t-t^2+m*δ*T/r≤δ := by
  let δ := a-r
  let C := (a-1+1/(4*a))/r
  let J := C*(1/a+1/r)-T/(a*r)
  let t := (r+1)*η/r
  change -δ≤-δ*C+t*η ∧ -δ*C+t*η≤0 ∧
    -m*δ/13≤δ*J+t-t^2+m*δ*T/r ∧ δ*J+t-t^2+m*δ*T/r≤δ
  have ha0 : 0<a := by linarith
  have hr : 13/2≤r := by linarith
  have hr0 : 0<r := by linarith
  have hd0 : 0≤δ := by dsimp [δ]; linarith
  have hd1 : δ≤1/2 := by dsimp [δ]; linarith
  have hia : 1/a≤1/7 := (div_le_div_iff₀ ha0 (by norm_num)).mpr (by linarith)
  have hir : 1/r≤2/13 := (div_le_div_iff₀ hr0 (by norm_num)).mpr (by linarith)
  have hiar : 1/(2*a*r)≤1/91 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith [mul_nonneg (show 0≤a-7 by linarith) (show 0≤r-13/2 by linarith)]
  have hia4 : 1/(4*a)≤1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hia40 : 0≤1/(4*a) := by positivity
  have hC0 : 0≤C := by
    exact div_nonneg (add_nonneg (by linarith only [ha]) hia40) hr0.le
  have hC1 : C≤1 := by
    dsimp [C]
    apply (div_le_one hr0).mpr
    linarith
  have hClo : 1/(4*r)≤C := by
    have hn : (1:ℝ)/4≤a-1+1/(4*a) := by linarith
    have he := div_le_div_of_nonneg_right hn hr0.le
    dsimp [C]
    convert he using 1; field_simp
  have hJ0 : 0≤J := by
    dsimp [J]
    have ht : T/(a*r)≤0 := div_nonpos_of_nonpos_of_nonneg hT1 (by positivity)
    have hc : 0≤C*(1/a+1/r) := by positivity
    linarith
  have hJ1 : J+1/r≤1 := by
    have hsum : 0≤1/a+1/r := by positivity
    have hc := mul_le_mul_of_nonneg_right hC1 hsum
    have ht : -T/(a*r)≤1/(2*a*r) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (show 0≤T+1/2 by linarith) (show 0≤a*r by positivity)]
    dsimp [J]
    have he : -T/(a*r)=-(T/(a*r)) := by ring
    rw [he] at ht
    nlinarith only [hc,ht,hia,hir,hiar]
  have ht0 : 0≤t := by dsimp [t]; positivity
  have htd : t≤δ/r := by
    dsimp [t]
    exact div_le_div_of_nonneg_right hη hr0.le
  have ht1 : t≤1 := by
    have hd : δ/r≤1 := (div_le_one hr0).mpr (hd1.trans (by linarith only [hr]))
    exact htd.trans hd
  have hK0 : 0≤t-t^2 := by nlinarith only [ht0,ht1]
  have hKd : t-t^2≤δ/r := by nlinarith only [htd,sq_nonneg t]
  have hp0 : -δ≤-δ*C+t*η := by
    have he := mul_le_mul_of_nonneg_left hC1 hd0
    have hte : 0≤t*η := mul_nonneg ht0 hη0
    nlinarith only [he,hte]
  have hp1 : -δ*C+t*η≤0 := by
    have he := mul_le_mul_of_nonneg_left hClo hd0
    have ht := mul_le_mul htd hη1 hη0 (by positivity : 0≤δ/r)
    have hi : δ*(1/(4*r))=(δ/r)*(1/4) := by ring
    rw [hi] at he
    calc
      -δ*C+t*η = t*η-δ*C := by ring
      _ ≤ 0 := sub_nonpos.mpr (ht.trans he)
  have hMhi : m*δ*T/r≤0 := by
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hT1) hr0.le
  have hMlo : -m*δ/13≤m*δ*T/r := by
    have ht := mul_le_mul_of_nonneg_left hT0 (show 0≤m*δ by positivity)
    have htr := div_le_div_of_nonneg_right ht hr0.le
    have hir' := mul_le_mul_of_nonneg_left hir (show 0≤m*δ/2 by positivity)
    have he : m*δ*(-(1:ℝ)/2)/r=-(m*δ/2*(1/r)) := by ring
    rw [he] at htr
    nlinarith only [htr,hir']
  have hVlo : -m*δ/13≤δ*J+t-t^2+m*δ*T/r := by
    have hj : 0≤δ*J := mul_nonneg hd0 hJ0
    calc
      -m*δ/13 ≤ m*δ*T/r := hMlo
      _ ≤ (δ*J+(t-t^2))+m*δ*T/r := le_add_of_nonneg_left (add_nonneg hj hK0)
      _ = _ := by ring
  have hVhi : δ*J+t-t^2+m*δ*T/r≤δ := by
    have hj := mul_le_mul_of_nonneg_left hJ1 hd0
    have he : δ*(J+1/r)=δ*J+δ/r := by ring
    rw [he] at hj
    nlinarith only [hj,hKd,hMhi]
  exact ⟨hp0,hp1,hVlo,hVhi⟩

end ArithmeticTopology.PronicCentralEstimates
#print axioms ArithmeticTopology.PronicCentralEstimates.scalar_errors
