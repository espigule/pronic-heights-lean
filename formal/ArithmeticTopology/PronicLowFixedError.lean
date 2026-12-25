import ArithmeticTopology.PronicLowFixedRemainders
import ArithmeticTopology.PronicLowFixedDrift
import ArithmeticTopology.PronicRationalErrors

/-! Actual fixed-word errors at the same central coordinate. -/
set_option maxHeartbeats 1600000
noncomputable section
namespace ArithmeticTopology.PronicLowFixedError
open CentralWords PronicParabolicWords PronicOuterWords PronicFixedCoordinates
open PronicFixedLayerDrift PronicLowFixedNumerics PronicLowFixedRemainders
open PronicLowFixedDrift

private theorem combine {A B C D E F G M δ : ℝ} (hM : 11≤M) (hδ : 0<δ)
    (hA : |A-B|<4*δ) (hC : |C-D|≤M*δ)
    (hD : |D-E|≤δ/16) (hF : |B-F|≤δ) (hid : G=A+C) :
    |G-(F+E)|<2*M*δ := by
  have he : G-(F+E)=(A-B)+(C-D)+(D-E)+(B-F) := by rw [hid]; ring
  rw [he]
  have h1 := abs_add ((A-B)+(C-D)+(D-E)) (B-F)
  have h2 := abs_add ((A-B)+(C-D)) (D-E)
  have h3 := abs_add (A-B) (C-D)
  have hm : (M+81/16)*δ<2*M*δ := by nlinarith
  nlinarith

private theorem rational_small {q x z : ℝ} (hq : 4≤q) (hx : q-1/2≤x)
    (hxq : x<q) (hz0 : 0≤z) (hz : z≤2*q) :
    |(q-1)*(q-2)/(x-1)^2-1+z/(x-1)-(z-1)/(q-1)|<4*(q-x) ∧
    |(2-x)*(q-1)*(q-2)/(x-1)^2-2+z/(x-1)-
      (z-((q-1)^2+1))/(q-1)|<4*(q-x) ∧
    |(q-1)*(q-2)/(x-1)^2-z/(x-1)-(q-2-z)/(q-1)|<4*(q-x) ∧
    |(2-x)*(q-1)*(q-2)/(x-1)^2-z/(x-1)+((q-2)^2+z)/(q-1)|<4*(q-x) := by
  have hr : 0<x-1 := by linarith
  have ha : 0<q-1 := by linarith
  have hδ : 0<q-x := sub_pos.mpr hxq
  obtain ⟨h1,h2,h3,h4⟩ := PronicRationalErrors.rational_trace_errors (by linarith) (by linarith) hxq.le hz0 hz
  have hb := rational_coefficient hq hx
  have hc : 2*(q-1)/(x-1)^2+2*q/((q-1)*(x-1))<4 := by
    have hp : 0<(q-1)/(x-1) := div_pos ha hr
    linarith
  have hv := mul_lt_mul_of_pos_left hc hδ
  have hs := mul_lt_mul_of_pos_left hb hδ
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

/-- The actual left fixed words differ from their same-central-coordinate
limits by less than2m delta in both trace coordinates. -/
theorem fixedW_error {q : ℤ} {x : ℝ} {m i : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hi : i≤1)
    (hs : 0≤leftPhase q x m) (hz : x^(m+i)*leftPhase q x m≤5*(q:ℝ)/4) :
    |(run x (1,1) (fixedW q m i)).2-
      (((q:ℝ)^i*centralW q x m-1)/((q:ℝ)-1)+layerV i q)|<2*(m:ℝ)*((q:ℝ)-x) ∧
    |(run x (1,1) (fixedW q m i)).1+(run x (1,1) (fixedW q m i)).2-
      (((q:ℝ)^i*centralW q x m-((q:ℝ)-1)^2-1)/((q:ℝ)-1)+layerS i q)|<2*(m:ℝ)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hr : x-1≠0 := ne_of_gt (by linarith : 0<x-1)
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hδ : 0<(q:ℝ)-x := sub_pos.mpr hxq
  have hz0 : 0≤x^(m+i)*leftPhase q x m := mul_nonneg (pow_nonneg hx0.le _) hs
  have hz2 : x^(m+i)*leftPhase q x m≤2*(q:ℝ) := by linarith
  obtain ⟨rV,rS,_,_⟩ := rational_small hqR hx hxq hz0 hz2
  obtain ⟨eV,eS⟩ := left_errors hq hx hxq.le hm hi hs hz
  obtain ⟨dV,dS⟩ := PronicLowFixedDrift.layer_drift hqR hx hxq.le i
  have hez : x^i*centralW q x m=x^(m+i)*leftPhase q x m := by unfold centralW; rw [pow_add]; ring
  have hc := PronicLowFixedDrift.coordinate_drift hqR hx hxq.le hi
    (show 0≤centralW q x m by unfold centralW; positivity) (by simpa only [hez] using hz2)
  have cV : |(x^(m+i)*leftPhase q x m-1)/((q:ℝ)-1)-
      ((q:ℝ)^i*centralW q x m-1)/((q:ℝ)-1)|≤((q:ℝ)-x) := by
    convert hc using 1
    rw [←hez,←abs_neg]
    congr 1
    ring
  have cS : |(x^(m+i)*leftPhase q x m-((q:ℝ)-1)^2-1)/((q:ℝ)-1)-
      ((q:ℝ)^i*centralW q x m-((q:ℝ)-1)^2-1)/((q:ℝ)-1)|≤((q:ℝ)-x) := by
    convert cV using 1
    congr 1
    ring
  obtain ⟨fV,fS⟩ := fixedW_trace q x hr m i (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  rw [hb] at fV fS
  constructor
  · exact combine hmR hδ rV eV dV cV fV
  · have rs' : |(2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-2+
        x^(m+i)*leftPhase q x m/(x-1)-
        (x^(m+i)*leftPhase q x m-((q:ℝ)-1)^2-1)/((q:ℝ)-1)|<4*((q:ℝ)-x) := by
      convert rS using 1
      congr 1
      ring
    have ff : (run x (1,1) (fixedW q m i)).1+(run x (1,1) (fixedW q m i)).2=
        (2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-2+x^(m+i)*leftPhase q x m/(x-1)+
        ((q:ℝ)-x)*x^(m+i-1)/2*((1+leftPhase q x m)/(x-1)^2+
          (-(i:ℝ)-1-(2*(m:ℝ)+i-1)*leftPhase q x m)/(x-1)) := by rw [fS]; ring
    exact combine hmR hδ rs' eS dS cS ff

/-- The actual right fixed words satisfy the same2m delta error bound;
this uses the corrected nonlinear estimate. -/
theorem fixedU_error {q : ℤ} {x : ℝ} {m i : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hi : i≤1)
    (ht : 0≤rightPhase q x m) (hz : x^(m+i+1)*rightPhase q x m≤2*(q:ℝ)) :
    |(run x (1,1) (fixedU q m i)).2-
      (((q:ℝ)-2-(q:ℝ)^i*centralU q x m)/((q:ℝ)-1)+layerV i q)|<2*(m:ℝ)*((q:ℝ)-x) ∧
    |(run x (1,1) (fixedU q m i)).1+(run x (1,1) (fixedU q m i)).2-
      (-(((q:ℝ)-2)^2+(q:ℝ)^i*centralU q x m)/((q:ℝ)-1)+layerS i q)|<2*(m:ℝ)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hr : x-1≠0 := ne_of_gt (by linarith : 0<x-1)
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hδ : 0<(q:ℝ)-x := sub_pos.mpr hxq
  have hz0 : 0≤x^(m+i+1)*rightPhase q x m := mul_nonneg (pow_nonneg hx0.le _) ht
  obtain ⟨_,_,rV,rS⟩ := rational_small hqR hx hxq hz0 hz
  obtain ⟨eV,eS⟩ := right_errors hq hx hxq.le hm hi ht hz
  obtain ⟨dV,dS⟩ := PronicLowFixedDrift.layer_drift hqR hx hxq.le i
  have hez : x^i*centralU q x m=x^(m+i+1)*rightPhase q x m := by
    unfold centralU
    rw [show m+i+1=(m+1)+i by omega,pow_add]
    ring
  have hc := PronicLowFixedDrift.coordinate_drift hqR hx hxq.le hi
    (show 0≤centralU q x m by unfold centralU; positivity) (by simpa only [hez] using hz)
  have cV : |((q:ℝ)-2-x^(m+i+1)*rightPhase q x m)/((q:ℝ)-1)-
      ((q:ℝ)-2-(q:ℝ)^i*centralU q x m)/((q:ℝ)-1)|≤((q:ℝ)-x) := by
    convert hc using 1
    rw [←hez]
    congr 1
    ring
  have cS : |-(((q:ℝ)-2)^2+x^(m+i+1)*rightPhase q x m)/((q:ℝ)-1)-
      -(((q:ℝ)-2)^2+(q:ℝ)^i*centralU q x m)/((q:ℝ)-1)|≤((q:ℝ)-x) := by
    convert cV using 1
    congr 1
    ring
  obtain ⟨fV,fS⟩ := fixedU_trace q x hr m i (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  rw [hb] at fV fS
  constructor
  · exact combine hmR hδ rV eV dV cV fV
  · have rs' : |(2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-
        x^(m+i+1)*rightPhase q x m/(x-1)-
        -(((q:ℝ)-2)^2+x^(m+i+1)*rightPhase q x m)/((q:ℝ)-1)|<4*((q:ℝ)-x) := by
      convert rS using 1
      congr 1
      ring
    have ff : (run x (1,1) (fixedU q m i)).1+(run x (1,1) (fixedU q m i)).2=
        (2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-x^(m+i+1)*rightPhase q x m/(x-1)+
        ((q:ℝ)-x)*x^(m+i)/2*((1-rightPhase q x m)/(x-1)^2+
          (-(i:ℝ)-1+(2*(m:ℝ)+i+1)*rightPhase q x m)/(x-1)) := by rw [fS]; ring
    exact combine hmR hδ rs' eS dS cS ff

end ArithmeticTopology.PronicLowFixedError
#print axioms ArithmeticTopology.PronicLowFixedError.fixedW_error
#print axioms ArithmeticTopology.PronicLowFixedError.fixedU_error
