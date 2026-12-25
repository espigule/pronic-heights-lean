import ArithmeticTopology.PronicLowFixedScale
import ArithmeticTopology.PronicOuterCapture

set_option maxHeartbeats 1400000
noncomputable section
namespace ArithmeticTopology.PronicLowFixedCellCapture
open CentralWords PronicParabolicWords PronicOuterWords PronicFixedCoordinates
open PronicFixedCells PronicFixedLayerDrift PronicOuterThresholds

private theorem layer_bounds {q : ℝ} {i : ℕ} (hq : 4≤q) (hi : i≤1) :
    -(1:ℝ)/4≤layerV i q ∧ layerV i q≤1/(q-1) ∧ tau0 q<1 := by
  have ha : 0<q-1 := by linarith
  have hq0 : 0<q := by linarith
  have hiR : (i:ℝ)≤1 := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have he0 : 0≤1/(4*(q-1)^2) := by positivity
  have he1 : 1/(4*(q-1)^2)≤1/(q-1) :=
    (div_le_div_iff₀ (by positivity) ha).mpr (by nlinarith)
  have ht : 1/(2*q^2)≤1/q := (div_le_div_iff₀ (by positivity) hq0).mpr (by nlinarith)
  have hqinv : 0<1/q := by positivity
  dsimp [layerV,tau0]
  constructor
  · linarith
  constructor
  · linarith
  · have he : 2/q=2*(1/q) := by ring
    rw [he]
    linarith

private theorem physical_caps {q eta Z : ℝ} {i : ℕ}
    (hq : 4≤q) (hi : i≤1) (heta : 0≤eta) :
    (Inside q (WCell q i eta) (-Z) → q^i*Z<5*q/4) ∧
    (Inside q (UCell q i eta) Z → q^i*Z<2*q) := by
  have ha : 0<q-1 := by linarith
  have hq0 : 0<q := by linarith
  have hp : 0<q^i/(q-1) := by positivity
  obtain ⟨hl,hu,ht⟩ := layer_bounds hq hi
  constructor
  · intro hc
    have he : (0:ℝ)≤(WCell q i eta).slope*(WCell q i eta).eta := mul_nonneg hp.le heta
    obtain ⟨hV,_⟩ := inside_trace_bounds (V:=(WCell q i eta).v-(WCell q i eta).slope*(-Z))
      (S:=(WCell q i eta).s-(WCell q i eta).slope*(-Z)) hp hc he (by simp) (by simp)
    have hupper := (abs_lt.mp hV).2
    have h : -1+(q-1)*layerV i q+q^i*Z<tau0 q*(q-1) := by
      have heq : (WCell q i eta).v-(WCell q i eta).slope*(-Z)=
          (-1+(q-1)*layerV i q+q^i*Z)/(q-1) := by dsimp [WCell]; field_simp; ring
      rw [heq] at hupper
      exact (div_lt_iff₀ ha).mp hupper
    have hmul := mul_lt_mul_of_pos_right ht ha
    have hlmul := mul_le_mul_of_nonneg_left hl ha.le
    nlinarith
  · intro hc
    have he : (0:ℝ)≤(UCell q i eta).slope*(UCell q i eta).eta := mul_nonneg hp.le heta
    obtain ⟨hV,_⟩ := inside_trace_bounds (V:=(UCell q i eta).v-(UCell q i eta).slope*Z)
      (S:=(UCell q i eta).s-(UCell q i eta).slope*Z) hp hc he (by simp) (by simp)
    have hlower := (abs_lt.mp hV).1
    have h : -(tau0 q)*(q-1)<q-2+(q-1)*layerV i q-q^i*Z := by
      have heq : (UCell q i eta).v-(UCell q i eta).slope*Z=
          (q-2+(q-1)*layerV i q-q^i*Z)/(q-1) := by dsimp [UCell]; field_simp; ring
      rw [heq] at hlower
      exact (lt_div_iff₀ ha).mp hlower
    have hmul := mul_lt_mul_of_pos_right ht ha
    have humul : (q-1)*layerV i q≤1 := by
      have he := mul_le_mul_of_nonneg_left hu ha.le
      simpa only [mul_one_div_cancel ha.ne'] using he
    nlinarith

theorem W_cell_interior {q : ℤ} {x eta : ℝ} {m i : ℕ}
    (hq : 4≤q) (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hi : i≤1)
    (hs : 0≤leftPhase q x m)
    (hAllowance : 2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1))≤(q:ℝ)^i/((q:ℝ)-1)*eta)
    (hc : Inside q (WCell q i eta) (-centralW q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hqp : (0:ℝ)<q := by linarith
  have hp : 0<(q:ℝ)^i/((q:ℝ)-1) := by positivity
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  have hE0 : 0≤2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) := by positivity
  have heta := nonneg_of_mul_nonneg_right (hE0.trans hAllowance) hp
  have hz0 : 0≤centralW q x m := mul_nonneg (by positivity) hs
  have hcap := (physical_caps hqR hi heta).1 hc
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hxq.le i) hz0
  have hphys : x^(m+i)*leftPhase q x m≤5*(q:ℝ)/4 := by
    have he : x^(m+i)*leftPhase q x m=x^i*centralW q x m := by dsimp [centralW]; rw [pow_add]; ring
    rw [he]
    exact hpow.trans hcap.le
  obtain ⟨ev,es⟩ := PronicLowFixedScale.fixedW_cell_error (eta:=eta) hq hx hxq hm hi hs hphys
  obtain ⟨hv,hS⟩ := inside_trace_bounds hp hc hAllowance ev.le es.le
  exact PronicOuterCapture.limiting_trace_interior (by omega) (by linarith) hxq.le
    (fixedW q m i) (W_admissible (by omega) m (m+i-2)) hv.le hS.le

theorem U_cell_interior {q : ℤ} {x eta : ℝ} {m i : ℕ}
    (hq : 4≤q) (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hi : i≤1)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hAllowance : 2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1))≤(q:ℝ)^i/((q:ℝ)-1)*eta)
    (hc : Inside q (UCell q i eta) (centralU q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hqp : (0:ℝ)<q := by linarith
  have hp : 0<(q:ℝ)^i/((q:ℝ)-1) := by positivity
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  have hE0 : 0≤2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) := by positivity
  have heta := nonneg_of_mul_nonneg_right (hE0.trans hAllowance) hp
  have hz0 : 0≤centralU q x m := mul_nonneg (by positivity) ht
  have hcap := (physical_caps hqR hi heta).2 hc
  have hpow := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0.le hxq.le i) hz0
  have hphys : x^(m+i+1)*rightPhase q x m≤2*(q:ℝ) := by
    have he : x^(m+i+1)*rightPhase q x m=x^i*centralU q x m := by
      dsimp [centralU]; rw [show m+i+1=(m+1)+i by omega,pow_add]; ring
    rw [he]
    exact hpow.trans hcap.le
  obtain ⟨ev,es⟩ := PronicLowFixedScale.fixedU_cell_error (eta:=eta) hq hx hxq hm hi hs ht hphys
  obtain ⟨hv,hS⟩ := inside_trace_bounds hp hc hAllowance ev.le es.le
  exact PronicOuterCapture.limiting_trace_interior (by omega) (by linarith) hxq.le
    (fixedU q m i) (U_admissible (by omega) (m+1) (m+i)) hv.le hS.le
end ArithmeticTopology.PronicLowFixedCellCapture
#print axioms ArithmeticTopology.PronicLowFixedCellCapture.W_cell_interior
#print axioms ArithmeticTopology.PronicLowFixedCellCapture.U_cell_interior
