import ArithmeticTopology.PronicNegativeCells

set_option maxHeartbeats 1800000
noncomputable section
namespace ArithmeticTopology.PronicNegativeCapture
open CentralWords PronicOuterWords PronicNegativeCoordinates PronicNegativeError
open PronicFixedCells PronicNegativeCells PronicNegativeLayerDrift

theorem W_cell_interior {q : ℤ} {x eta : ℝ} {m k : ℕ}
    (hq : 4≤q) (hq7 : q≤7) (hx : (q:ℝ)-1/2≤x) (hxq : x<q)
    (hm : 11≤m) (hk0 : 1≤k) (hk : k≤2) (hs : 0≤leftPhase q x m)
    (hAllowance : (2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1))≤eta/(((q:ℝ)-1)*(q:ℝ)^k))
    (hc : Inside q (LowQGuardCells.W q (k+2) eta) (-PronicFixedCoordinates.centralW q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hqp : (0:ℝ)<q := by linarith
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  have hp : 0<1/(((q:ℝ)-1)*(q:ℝ)^k) := by positivity
  have hE0 : (0:ℝ)≤(2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by positivity
  have heta : 0≤eta := by
    have hh : 0≤1/(((q:ℝ)-1)*(q:ℝ)^k)*eta := by
      simpa only [div_eq_mul_inv,one_mul,mul_comm] using hE0.trans hAllowance
    exact nonneg_of_mul_nonneg_right hh hp
  rw [(cell_formulas hqR hk0 hk).1] at hc
  have hcap := (physical_caps hq hq7 hk0 hk heta).1 hc
  have hez := left_central q hx0.ne' m k (by omega)
  have hphys : x^(m-k)*leftPhase q x m≤2*(q:ℝ) := by
    rw [←hez]
    apply (div_le_iff₀ (pow_pos hx0 k)).mpr
    have hpw := pow_le_pow_left₀ hρ.le hx k
    exact hcap.le.trans (mul_le_mul_of_nonneg_left hpw (by positivity))
  obtain ⟨ev,es⟩ := negativeW_error hq hx hxq hm hk0 hk hs hphys
  have hd := PronicLowFixedScale.phase_displacement hq hx hxq.le hs
  have hmd : (2*(m:ℝ)+7)*((q:ℝ)-x)≤(2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by
    have hh := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤2*(m:ℝ)+7)
    simpa only [mul_one_div] using hh
  have hev : |(run x (1,1) (negativeW q m k)).2-
      ((wCell q k eta).v-(wCell q k eta).slope*(-PronicFixedCoordinates.centralW q x m))|≤
      (2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by
    convert ev.le.trans hmd using 1
    dsimp [wCell]
    congr 1
    field_simp
    ring
  have hes : |(run x (1,1) (negativeW q m k)).1+(run x (1,1) (negativeW q m k)).2-
      ((wCell q k eta).s-(wCell q k eta).slope*(-PronicFixedCoordinates.centralW q x m))|≤
      (2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by
    convert es.le.trans hmd using 1
    dsimp [wCell]
    congr 1
    field_simp
    ring
  obtain ⟨hv,hS⟩ := inside_trace_bounds hp hc (by simpa [wCell,div_eq_mul_inv,mul_comm] using hAllowance) hev hes
  exact PronicOuterCapture.limiting_trace_interior (by omega) (by linarith) hxq.le
    (negativeW q m k) (negativeW_admissible (by omega) m k) hv.le hS.le

theorem U_cell_interior {q : ℤ} {x eta : ℝ} {m k : ℕ}
    (hq : 4≤q) (hq7 : q≤7) (hx : (q:ℝ)-1/2≤x) (hxq : x<q)
    (hm : 11≤m) (hk0 : 1≤k) (hk : k≤2) (hs : 0≤leftPhase q x m)
    (ht : 0≤rightPhase q x m)
    (hAllowance : (2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1))≤eta/(((q:ℝ)-1)*(q:ℝ)^k))
    (hc : Inside q (LowQGuardCells.U q (k+1) eta) (PronicFixedCoordinates.centralU q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hqp : (0:ℝ)<q := by linarith
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  have hp : 0<1/(((q:ℝ)-1)*(q:ℝ)^k) := by positivity
  have hE0 : (0:ℝ)≤(2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by positivity
  have heta : 0≤eta := by
    have hh : 0≤1/(((q:ℝ)-1)*(q:ℝ)^k)*eta := by
      simpa only [div_eq_mul_inv,one_mul,mul_comm] using hE0.trans hAllowance
    exact nonneg_of_mul_nonneg_right hh hp
  rw [(cell_formulas hqR hk0 hk).2] at hc
  have hcap := (physical_caps hq hq7 hk0 hk heta).2 hc
  have hez := right_central q hx0.ne' m k (by omega)
  have hphys : x^(m-k+1)*rightPhase q x m≤2*(q:ℝ) := by
    rw [←hez]
    apply (div_le_iff₀ (pow_pos hx0 k)).mpr
    have hpw := pow_le_pow_left₀ hρ.le hx k
    exact hcap.le.trans (mul_le_mul_of_nonneg_left hpw (by positivity))
  obtain ⟨ev,es⟩ := negativeU_error hq hx hxq hm hk0 hk ht hphys
  have hd := PronicLowFixedScale.phase_displacement hq hx hxq.le hs
  have hmd : (2*(m:ℝ)+7)*((q:ℝ)-x)≤(2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by
    have hh := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤2*(m:ℝ)+7)
    simpa only [mul_one_div] using hh
  have hev : |(run x (1,1) (negativeU q m k)).2-
      ((uCell q k eta).v-(uCell q k eta).slope*PronicFixedCoordinates.centralU q x m)|≤
      (2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by
    convert ev.le.trans hmd using 1
    dsimp [uCell]
    congr 1
    field_simp
    ring
  have hes : |(run x (1,1) (negativeU q m k)).1+(run x (1,1) (negativeU q m k)).2-
      ((uCell q k eta).s-(uCell q k eta).slope*PronicFixedCoordinates.centralU q x m)|≤
      (2*(m:ℝ)+7)/(2*((q:ℝ)-1/2)^(m-1)) := by
    convert es.le.trans hmd using 1
    dsimp [uCell]
    congr 1
    field_simp
    ring
  obtain ⟨hv,hS⟩ := inside_trace_bounds hp hc (by simpa [uCell,div_eq_mul_inv,mul_comm] using hAllowance) hev hes
  exact PronicOuterCapture.limiting_trace_interior (by omega) (by linarith) hxq.le
    (negativeU q m k) (negativeU_admissible (by omega) m k) hv.le hS.le

end ArithmeticTopology.PronicNegativeCapture
#print axioms ArithmeticTopology.PronicNegativeCapture.W_cell_interior
#print axioms ArithmeticTopology.PronicNegativeCapture.U_cell_interior
