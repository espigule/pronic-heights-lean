import ArithmeticTopology.PronicLowFixedNumerics
import ArithmeticTopology.PronicFixedLayerDrift

noncomputable section
namespace ArithmeticTopology.PronicLowFixedDrift
open PronicLowFixedNumerics PronicFixedLayerDrift

/-- The common layer drift is bounded without a derivative estimate. -/
theorem layer_drift {q x : ℝ} (hq : 4≤q) (hx : q-1/2≤x) (hxq : x≤q) (i : ℕ) :
    |layerV i x-layerV i q|≤(q-x)/16 ∧
    |layerS i x-layerS i q|≤(q-x)/16 := by
  have hr : 0<x-1 := by linarith
  have ha : 0<q-1 := by linarith
  have hδ : 0≤q-x := sub_nonneg.mpr hxq
  have he : 1/(4*(x-1)^2)-1/(4*(q-1)^2)=
      (q-x)*((q-1)+(x-1))/(4*(x-1)^2*(q-1)^2) := by field_simp; ring
  have hD0 : 0≤1/(4*(x-1)^2)-1/(4*(q-1)^2) := by rw [he]; positivity
  have hD : 1/(4*(x-1)^2)-1/(4*(q-1)^2)≤(q-x)/(2*(x-1)^2*(q-1)) := by
    rw [he]
    calc
      _ ≤ (q-x)*(2*(q-1))/(4*(x-1)^2*(q-1)^2) := by gcongr; linarith
      _ = _ := by field_simp; ring
  have hlin : 1/(4*(x-1))-1/(4*(q-1))=(q-x)/(4*(x-1)*(q-1)) := by field_simp; ring
  have hL0 : 0≤1/(4*(x-1))-1/(4*(q-1)) := by rw [hlin]; positivity
  have hB : (q-x)/(2*(x-1)^2*(q-1))+(q-x)/(4*(x-1)*(q-1))≤(q-x)/16 := by
    calc
      _ = (q-x)*(1/(2*(x-1)^2*(q-1))+1/(4*(x-1)*(q-1))) := by ring
      _ ≤ (q-x)*(1/16) := mul_le_mul_of_nonneg_left (layer_coefficient hq hx).le hδ
      _ = _ := by ring
  constructor
  · have hid : layerV i x-layerV i q=1/(4*(x-1)^2)-1/(4*(q-1)^2) := by unfold layerV; ring
    rw [hid,abs_of_nonneg hD0]
    have hz : 0≤(q-x)/(4*(x-1)*(q-1)) := by positivity
    linarith
  · have hid : layerS i x-layerS i q=
        (1/(4*(x-1)^2)-1/(4*(q-1)^2))-(1/(4*(x-1))-1/(4*(q-1))) := by unfold layerS; ring
    rw [hid]
    calc
      _ ≤ |1/(4*(x-1)^2)-1/(4*(q-1)^2)|+|1/(4*(x-1))-1/(4*(q-1))| := abs_sub _ _
      _ = (1/(4*(x-1)^2)-1/(4*(q-1)^2))+(q-x)/(4*(x-1)*(q-1)) := by
        rw [abs_of_nonneg hD0,abs_of_nonneg hL0,hlin]
      _ ≤ (q-x)/(2*(x-1)^2*(q-1))+(q-x)/(4*(x-1)*(q-1)) := add_le_add_right hD _
      _ ≤ _ := hB

/-- Fixed offset one must be compared at the same central coordinate,
which changes z=xZ to qZ by a controlled amount. -/
theorem coordinate_drift {q x Z : ℝ} {i : ℕ} (hq : 4≤q)
    (hx : q-1/2≤x) (hxq : x≤q) (hi : i≤1) (hZ : 0≤Z) (hz : x^i*Z≤2*q) :
    |(q^i*Z-x^i*Z)/(q-1)|≤(q-x) := by
  have hx0 : 0<x := by linarith
  have ha : 0<q-1 := by linarith
  have hδ : 0≤q-x := sub_nonneg.mpr hxq
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl
  · simp only [pow_zero,one_mul,sub_self,zero_div,abs_zero]
    positivity
  · simp only [pow_one] at hz ⊢
    have hZbound : Z≤2*q/x := (le_div_iff₀ hx0).mpr (by nlinarith)
    have hid : (q*Z-x*Z)/(q-1)=(q-x)*Z/(q-1) := by ring
    rw [hid,abs_of_nonneg (by positivity)]
    calc
      _ ≤ (q-x)*(2*q/x)/(q-1) := by gcongr
      _ = (q-x)*(2*q/(x*(q-1))) := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
      _ ≤ (q-x)*1 := mul_le_mul_of_nonneg_left (coordinate_coefficient hq hx).le hδ
      _ = _ := by ring

/-- A fixed capture coordinate forces its phase into the half window. -/
theorem phase_half {q x v : ℝ} {p : ℕ} (hq : 4≤q) (hx : q-1/2≤x)
    (hp : 4≤p) (hv : 0≤v) (hz : x^p*v≤2*q) : v≤1/2 := by
  have hx2 : 2≤x := by linarith
  have hx0 : 0<x := by linarith
  have hq0 : 0<q := by linarith
  have h3 : (8:ℝ)≤x^3 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hx2 3
    norm_num at he
    exact he
  have h4 : 8*x≤x^4 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h3)]
  have h4p : x^4≤x^p := pow_le_pow_right₀ (by linarith : 1≤x) hp
  have hqp : 4*q≤x^p := by linarith
  have hm := mul_le_mul_of_nonneg_right hqp hv
  nlinarith

end ArithmeticTopology.PronicLowFixedDrift
#print axioms ArithmeticTopology.PronicLowFixedDrift.layer_drift
#print axioms ArithmeticTopology.PronicLowFixedDrift.coordinate_drift
#print axioms ArithmeticTopology.PronicLowFixedDrift.phase_half
