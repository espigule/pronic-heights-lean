import ArithmeticTopology.PronicScaleBounds

/-! Uniform rational bounds for the four actual-word error envelopes.
The estimates use elementary factor bounds, without a monotonicity certificate. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicEnvelopeBounds
open PronicScaleBounds

/-- Five elementary ratios control all rational coefficients. -/
theorem ratio_bounds {q x : ℝ} (hq : 8≤q) (hx : q-1/2≤x) :
    0<1/(x-1) ∧ 1/(x-1)≤2/13 ∧
    0<(q-1)/(x-1) ∧ (q-1)/(x-1)≤14/13 ∧
    0<q/(q-1) ∧ q/(q-1)≤8/7 ∧
    0<q/x ∧ q/x≤16/15 ∧ 0<1/x ∧ 1/x≤2/15 := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have ha : 0<q-1 := by linarith
  have hq0 : 0<q := by linarith
  refine ⟨by positivity,(div_le_iff₀ hr).mpr (by linarith),
    by positivity,(div_le_iff₀ hr).mpr (by linarith),
    by positivity,(div_le_iff₀ ha).mpr (by linarith),
    by positivity,(div_le_iff₀ hx0).mpr (by linarith),
    by positivity,(div_le_iff₀ hx0).mpr (by linarith)⟩

/-- Multiplying the actual small displacement by q and either scale
numerator leaves fixed rational bounds. -/
theorem displacement_bounds {q δ : ℝ} {m : ℕ} (hq : 8≤q) (hm : 4≤m)
    (_hd0 : 0≤δ) (hd : δ≤1/(2*(q-1/2)^(m-1))) :
    q*δ≤32/3375 ∧ (m:ℝ)*q*δ≤128/3375 ∧
      ((m:ℝ)+1)*q*δ≤160/3375 := by
  let ρ := q-1/2
  have hρ : 2≤ρ := by dsimp [ρ]; linarith
  have hρ0 : 0<ρ := by linarith
  have hq0 : 0≤q := by linarith
  obtain ⟨hD,hmD,hmpD⟩ := scale_four_bounds hρ hm
  have hr := ratio_bounds hq (show q-1/2≤ρ by rfl)
  have hqρ : q/ρ≤16/15 := hr.2.2.2.2.2.2.2.1
  have hiρ : 1/ρ≤2/15 := hr.2.2.2.2.2.2.2.2.2
  have hbase : q/(2*ρ^3)≤32/3375 := by
    calc
      q/(2*ρ^3)=(q/ρ)/2*(1/ρ)*(1/ρ) := by simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
      _ ≤ (16/15:ℝ)/2*(2/15)*(2/15) := by gcongr
      _ = 32/3375 := by norm_num
  have hdD : δ≤1/(2*ρ^(m-1)) := hd
  have hfirst : q*δ≤q/(2*ρ^3) := by
    calc
      q*δ≤q*(1/(2*ρ^(m-1))) := mul_le_mul_of_nonneg_left hdD hq0
      _ ≤ q*(1/(2*ρ^3)) := mul_le_mul_of_nonneg_left hD hq0
      _ = q/(2*ρ^3) := by ring
  have hsecond : (m:ℝ)*q*δ≤4*(q/(2*ρ^3)) := by
    calc
      (m:ℝ)*q*δ=q*((m:ℝ)*δ) := by ring
      _ ≤ q*((m:ℝ)*(1/(2*ρ^(m-1)))) := by gcongr
      _ = q*((m:ℝ)/(2*ρ^(m-1))) := by ring
      _ ≤ q*(4/(2*ρ^3)) := mul_le_mul_of_nonneg_left hmD hq0
      _ = 4*(q/(2*ρ^3)) := by ring
  have hthird : ((m:ℝ)+1)*q*δ≤5*(q/(2*ρ^3)) := by
    calc
      ((m:ℝ)+1)*q*δ=q*(((m:ℝ)+1)*δ) := by ring
      _ ≤ q*(((m:ℝ)+1)*(1/(2*ρ^(m-1)))) := by gcongr
      _ = q*(((m:ℝ)+1)/(2*ρ^(m-1))) := by ring
      _ ≤ q*(5/(2*ρ^3)) := mul_le_mul_of_nonneg_left hmpD hq0
      _ = 5*(q/(2*ρ^3)) := by ring
  exact ⟨le_trans hfirst hbase,by linarith,by linarith⟩

private theorem WV_bound {d md p t a b : ℝ}
    (_hd0 : 0≤d) (hd : d≤32/3375) (_hmd0 : 0≤md) (hmd : md≤128/3375)
    (hp0 : 0≤p) (hp : p≤16/15) (ht0 : 0≤t) (ht : t≤2/13)
    (ha0 : 0≤a) (ha : a≤14/13) (hb0 : 0≤b) (hb : b≤8/7) :
    d*(2*a*t+b*t)+p/4*(t^2+t)+d*p/2*t^2+md*p*t<1/5 := by
  calc
    _ ≤ (32/3375:ℝ)*(2*(14/13)*(2/13)+(8/7)*(2/13))+
      (16/15)/4*((2/13)^2+2/13)+(32/3375)*(16/15)/2*(2/13)^2+
      (128/3375)*(16/15)*(2/13) := by gcongr
    _ < 1/5 := by norm_num

private theorem WS_bound {d md p t a b e : ℝ}
    (_hd0 : 0≤d) (hd : d≤32/3375) (_hmd0 : 0≤md) (hmd : md≤128/3375)
    (hp0 : 0≤p) (hp : p≤16/15) (ht0 : 0≤t) (ht : t≤2/13)
    (ha0 : 0≤a) (ha : a≤14/13) (hb0 : 0≤b) (hb : b≤8/7)
    (he0 : 0≤e) (he : e≤2/15) :
    d*(2*a*t+a+b*t)+p/4*(t^2+e*t)+d*p/2*t^2+md*p*t<1/5 := by
  calc
    _ ≤ (32/3375:ℝ)*(2*(14/13)*(2/13)+14/13+(8/7)*(2/13))+
      (16/15)/4*((2/13)^2+(2/15)*(2/13))+
      (32/3375)*(16/15)/2*(2/13)^2+(128/3375)*(16/15)*(2/13) := by gcongr
    _ < 1/5 := by norm_num

private theorem UV_bound {d md p t a b : ℝ}
    (_hd0 : 0≤d) (hd : d≤32/3375) (_hmd0 : 0≤md) (hmd : md≤160/3375)
    (hp0 : 0≤p) (hp : p≤16/15) (ht0 : 0≤t) (ht : t≤2/13)
    (ha0 : 0≤a) (ha : a≤14/13) (hb0 : 0≤b) (hb : b≤8/7) :
    d*(2*a*t+2*b*t)+(4/5)*p*(t^2+t)+d*p*t^2+2*md*p*t<1/5 := by
  calc
    _ ≤ (32/3375:ℝ)*(2*(14/13)*(2/13)+2*(8/7)*(2/13))+
      (4/5)*(16/15)*((2/13)^2+2/13)+(32/3375)*(16/15)*(2/13)^2+
      2*(160/3375)*(16/15)*(2/13) := by gcongr
    _ < 1/5 := by norm_num

private theorem US_bound {d md p t a b e : ℝ}
    (_hd0 : 0≤d) (hd : d≤32/3375) (_hmd0 : 0≤md) (hmd : md≤160/3375)
    (hp0 : 0≤p) (hp : p≤16/15) (ht0 : 0≤t) (ht : t≤2/13)
    (ha0 : 0≤a) (ha : a≤14/13) (hb0 : 0≤b) (hb : b≤8/7)
    (he0 : 0≤e) (he : e≤2/15) :
    d*(2*a*t+a+2*b*t)+(4/5)*p*(t^2+e*t)+d*p*t^2+2*md*p*t<1/5 := by
  calc
    _ ≤ (32/3375:ℝ)*(2*(14/13)*(2/13)+14/13+2*(8/7)*(2/13))+
      (4/5)*(16/15)*((2/13)^2+(2/15)*(2/13))+
      (32/3375)*(16/15)*(2/13)^2+2*(160/3375)*(16/15)*(2/13) := by gcongr
    _ < 1/5 := by norm_num

/-- The four explicit physical error envelopes are strictly below 1/(5q). -/
theorem envelopes_lt {q x δ : ℝ} {m : ℕ} (hq : 8≤q) (hx : q-1/2≤x)
    (hm : 4≤m) (hd0 : 0≤δ) (hd : δ≤1/(2*(q-1/2)^(m-1))) :
    δ*(2*(q-1)/(x-1)^2+q/((q-1)*(x-1)))+
      1/(4*x)*(1/(x-1)^2+1/(x-1))+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1))<1/(5*q) ∧
    δ*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+q/((q-1)*(x-1)))+
      (1/4)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1))<1/(5*q) ∧
    δ*(2*(q-1)/(x-1)^2+2*q/((q-1)*(x-1)))+
      (4/5)/x*(1/(x-1)^2+1/(x-1))+
      δ*q/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1))<1/(5*q) ∧
    δ*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+2*q/((q-1)*(x-1)))+
      (4/5)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
      δ*q/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1))<1/(5*q) := by
  obtain ⟨ht0,ht,ha0,ha,hb0,hb,hp0,hp,he0,he⟩ := ratio_bounds hq hx
  obtain ⟨hD,hMD,hMPD⟩ := displacement_bounds hq hm hd0 hd
  have hq0 : 0<q := by linarith
  have hx0 : 0<x := by linarith
  have hr0 : 0<x-1 := by linarith
  have ha0' : 0<q-1 := by linarith
  have hdq : 0≤q*δ := mul_nonneg hq0.le hd0
  have hmdq : 0≤(m:ℝ)*q*δ := by positivity
  have hmpdq : 0≤((m:ℝ)+1)*q*δ := by positivity
  have hWV := WV_bound hdq hD hmdq hMD hp0.le hp ht0.le ht ha0.le ha hb0.le hb
  have hWS := WS_bound hdq hD hmdq hMD hp0.le hp ht0.le ht ha0.le ha hb0.le hb he0.le he
  have hUV := UV_bound hdq hD hmpdq hMPD hp0.le hp ht0.le ht ha0.le ha hb0.le hb
  have hUS := US_bound hdq hD hmpdq hMPD hp0.le hp ht0.le ht ha0.le ha hb0.le hb he0.le he
  have eqWV : q*(δ*(2*(q-1)/(x-1)^2+q/((q-1)*(x-1)))+
      1/(4*x)*(1/(x-1)^2+1/(x-1))+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1))) =
      q*δ*(2*((q-1)/(x-1))*(1/(x-1))+(q/(q-1))*(1/(x-1)))+
      (q/x)/4*((1/(x-1))^2+1/(x-1))+
      (q*δ)*(q/x)/2*(1/(x-1))^2+((m:ℝ)*q*δ)*(q/x)*(1/(x-1)) := by simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
  have eqWS : q*(δ*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+q/((q-1)*(x-1)))+
      (1/4)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1))) =
      q*δ*(2*((q-1)/(x-1))*(1/(x-1))+(q-1)/(x-1)+(q/(q-1))*(1/(x-1)))+
      (q/x)/4*((1/(x-1))^2+(1/x)*(1/(x-1)))+
      (q*δ)*(q/x)/2*(1/(x-1))^2+((m:ℝ)*q*δ)*(q/x)*(1/(x-1)) := by simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
  have eqUV : q*(δ*(2*(q-1)/(x-1)^2+2*q/((q-1)*(x-1)))+
      (4/5)/x*(1/(x-1)^2+1/(x-1))+
      δ*q/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1))) =
      q*δ*(2*((q-1)/(x-1))*(1/(x-1))+2*(q/(q-1))*(1/(x-1)))+
      (4/5)*(q/x)*((1/(x-1))^2+1/(x-1))+
      (q*δ)*(q/x)*(1/(x-1))^2+2*(((m:ℝ)+1)*q*δ)*(q/x)*(1/(x-1)) := by simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
  have eqUS : q*(δ*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+2*q/((q-1)*(x-1)))+
      (4/5)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
      δ*q/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1))) =
      q*δ*(2*((q-1)/(x-1))*(1/(x-1))+(q-1)/(x-1)+2*(q/(q-1))*(1/(x-1)))+
      (4/5)*(q/x)*((1/(x-1))^2+(1/x)*(1/(x-1)))+
      (q*δ)*(q/x)*(1/(x-1))^2+2*(((m:ℝ)+1)*q*δ)*(q/x)*(1/(x-1)) := by simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
  have hquot : (1/5:ℝ)/q=1/(5*q) := by ring
  refine ⟨?_,?_,?_,?_⟩ <;> rw [←hquot] <;> apply (lt_div_iff₀ hq0).mpr
  · rw [mul_comm,eqWV]; exact hWV
  · rw [mul_comm,eqWS]; exact hWS
  · rw [mul_comm,eqUV]; exact hUV
  · rw [mul_comm,eqUS]; exact hUS

end ArithmeticTopology.PronicEnvelopeBounds
#print axioms ArithmeticTopology.PronicEnvelopeBounds.ratio_bounds
#print axioms ArithmeticTopology.PronicEnvelopeBounds.displacement_bounds
#print axioms ArithmeticTopology.PronicEnvelopeBounds.envelopes_lt
