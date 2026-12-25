import ArithmeticTopology.PronicNegativeLayerEstimates

set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicNegativeLayerDrift

def layer (x : ℝ) (h : ℕ) (k : ℝ) := (1/(x-1)^2+k/(x-1))/(4*x^h)

private theorem recip {x q : ℝ} (hx : 2≤x) (hxq : x≤q) :
    0≤1/q ∧ 1/q≤1/x ∧ 1/x≤1/2 ∧ 1/x-1/q≤(q-x)/4 := by
  have hx0 : 0<x := by linarith
  have hq0 : 0<q := by linarith
  have he : 1/x-1/q=(q-x)/(x*q) := by field_simp
  refine ⟨by positivity,one_div_le_one_div_of_le hx0 hxq,(div_le_iff₀ hx0).mpr (by linarith),?_⟩
  rw [he]
  apply div_le_div_of_nonneg_left (by linarith) (by norm_num : (0:ℝ)<4)
  nlinarith

private theorem pow_drift {A B d : ℝ} {h : ℕ} (hA : 0≤A) (hB : 0≤B)
    (hBA : B≤A) (hAh : A≤1/2) (hd : A-B≤d/4) (hd0 : 0≤d) (hh : h≤2) :
    0≤B^h ∧ B^h≤A^h ∧ A^h≤1 ∧ A^h-B^h≤d/4 := by
  have hh' : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases hh' with rfl|rfl|rfl
  · norm_num; positivity
  · simpa only [pow_one] using And.intro hB (And.intro hBA (And.intro (by linarith : A≤1) hd))
  · have he : A^2-B^2=(A-B)*(A+B) := by ring
    refine ⟨sq_nonneg B,pow_le_pow_left₀ hB hBA 2,?_,?_⟩
    · nlinarith
    · rw [he]
      calc
        _ ≤ (A-B)*1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ _ := by linarith

/-- The zero-phase layer is Lipschitz in the parameter at offsets one and two. -/
theorem layer_drift {q x k : ℝ} {h : ℕ} (hx : 3≤x) (hxq : x≤q)
    (hh : h≤2) (hk0 : 0≤k) (hk2 : k≤2) :
    |layer x h k-layer q h k|≤q-x := by
  have hd0 : 0≤q-x := by linarith
  obtain ⟨hb,hba,ha,hd⟩ := recip (by linarith : 2≤x) hxq
  obtain ⟨hd',hdc,hc,hcd⟩ := recip (by linarith : 2≤x-1) (by linarith : x-1≤q-1)
  have ha0 : 0≤1/x := hb.trans hba
  have hc0 : 0≤1/(x-1) := hd'.trans hdc
  obtain ⟨hbpow,hbapow,hapow,hpow⟩ := pow_drift ha0 hb hba ha hd hd0 hh
  have hcd' : 1/(x-1)-1/(q-1)≤(q-x)/4 := by convert hcd using 1; ring
  have hsq : (1/(x-1))^2-(1/(q-1))^2≤(q-x)/4 :=
    (pow_drift hc0 hd' hdc hc hcd' hd0 (by norm_num : 2≤2)).2.2.2
  have hsq0 : 0≤(1/(x-1))^2-(1/(q-1))^2 := by
    exact sub_nonneg.mpr (pow_le_pow_left₀ hd' hdc 2)
  have hbase : (1/(x-1))^2+k*(1/(x-1))≤5/4 := by
    calc
      _ ≤ (1/2:ℝ)^2+2*(1/2) := by gcongr
      _ = _ := by norm_num
  have hcd0 : 0≤1/(x-1)-1/(q-1) := sub_nonneg.mpr hdc
  have hbpow1 : (1/q)^h≤1 := hbapow.trans hapow
  have hrest : (1/(x-1))^2-(1/(q-1))^2+k*(1/(x-1)-1/(q-1))≤3*(q-x)/4 := by
    have hb' : k*(1/(x-1)-1/(q-1))≤2*((q-x)/4) := by gcongr
    linarith
  have he : layer x h k-layer q h k=
      ((1/x)^h-(1/q)^h)*((1/(x-1))^2+k*(1/(x-1)))/4+
      (1/q)^h*((1/(x-1))^2-(1/(q-1))^2+k*(1/(x-1)-1/(q-1)))/4 := by
    unfold layer
    simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow,one_mul]
    ring
  have hp0 : 0≤(1/x)^h-(1/q)^h := by linarith
  have hr0 : 0≤(1/(x-1))^2-(1/(q-1))^2+k*(1/(x-1)-1/(q-1)) := by positivity
  rw [he,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((q-x)/4)*(5/4)/4+1*(3*(q-x)/4)/4 := by gcongr
    _ ≤ _ := by nlinarith

/-- Comparison at the same central coordinate, at either negative fixed offset. -/
theorem coordinate_drift {q x Z : ℝ} {h : ℕ} (hq : 4≤q) (hx : q-1/2≤x)
    (hxq : x≤q) (hh : h≤2) (hZ : 0≤Z) (hz : Z/x^h≤2*q) :
    |(Z/x^h-Z/q^h)/(q-1)|≤2*(q-x) := by
  have hx0 : 0<x := by linarith
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  have hδ : 0≤q-x := by linarith
  have hh' : h=0 ∨ h=1 ∨ h=2 := by omega
  rcases hh' with rfl|rfl|rfl
  · simp only [pow_zero,div_one,sub_self,zero_div,abs_zero]; positivity
  · simp only [pow_one] at hz ⊢
    have he : (Z/x-Z/q)/(q-1)=(Z/x)*(q-x)/(q*(q-1)) := by field_simp; ring
    rw [he,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2*q)*(q-x)/(q*(q-1)) := by gcongr
      _ = 2*(q-x)/(q-1) := by field_simp; ring
      _ ≤ _ := div_le_self (by positivity) (by linarith)
  · have he : (Z/x^2-Z/q^2)/(q-1)=(Z/x^2)*(q-x)*(q+x)/(q^2*(q-1)) := by field_simp; ring
    rw [he,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (2*q)*(q-x)*(2*q)/(q^2*(q-1)) := by gcongr; linarith
      _ = 4*(q-x)/(q-1) := by field_simp; ring
      _ ≤ _ := (div_le_iff₀ ha).mpr (by nlinarith)

end ArithmeticTopology.PronicNegativeLayerDrift
#print axioms ArithmeticTopology.PronicNegativeLayerDrift.layer_drift
#print axioms ArithmeticTopology.PronicNegativeLayerDrift.coordinate_drift
