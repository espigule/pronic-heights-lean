import ArithmeticTopology.PronicNegativeRemainders
import ArithmeticTopology.PronicRationalErrors

/-! Actual fixed-word errors at offsets one and two below the central scale. -/
set_option maxHeartbeats 1800000
noncomputable section
namespace ArithmeticTopology.PronicNegativeError
open CentralWords PronicParabolicWords PronicOuterWords PronicFixedCoordinates
open PronicNegativeCoordinates PronicNegativeRemainders PronicNegativeLayerDrift
open PronicLowFixedNumerics

private theorem combine {A B C D E F G M δ : ℝ} (_hδ : 0<δ)
    (hA : |A-B|<4*δ) (hC : |C-D|≤2*M*δ)
    (hD : |D-E|≤δ) (hF : |B-F|≤2*δ) (hid : G=A+C) :
    |G-(F+E)|<(2*M+7)*δ := by
  have he : G-(F+E)=(A-B)+(C-D)+(D-E)+(B-F) := by rw [hid]; ring
  rw [he]
  have h1 := abs_add ((A-B)+(C-D)+(D-E)) (B-F)
  have h2 := abs_add ((A-B)+(C-D)) (D-E)
  have h3 := abs_add (A-B) (C-D)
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

theorem negativeW_error {q : ℤ} {x : ℝ} {m k : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hklo : 1≤k) (hk : k≤2)
    (hs : 0≤leftPhase q x m) (hz : x^(m-k)*leftPhase q x m≤2*(q:ℝ)) :
    |(run x (1,1) (negativeW q m k)).2-
      ((centralW q x m/(q:ℝ)^k-1)/((q:ℝ)-1)+layer q k k)|<(2*(m:ℝ)+7)*((q:ℝ)-x) ∧
    |(run x (1,1) (negativeW q m k)).1+(run x (1,1) (negativeW q m k)).2-
      ((centralW q x m/(q:ℝ)^k-((q:ℝ)-1)^2-1)/((q:ℝ)-1)+layer q k ((k:ℝ)-1))|
        <(2*(m:ℝ)+7)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hr : x-1≠0 := ne_of_gt (by linarith : 0<x-1)
  have hδ : 0<(q:ℝ)-x := sub_pos.mpr hxq
  have hkR : (k:ℝ)≤2 := by exact_mod_cast hk
  have hkloR : (1:ℝ)≤k := by exact_mod_cast hklo
  have hz0 : 0≤x^(m-k)*leftPhase q x m := mul_nonneg (pow_nonneg hx0.le _) hs
  obtain ⟨rV,rS,_,_⟩ := rational_small hqR hx hxq hz0 hz
  obtain ⟨eV,eS⟩ := left_errors hq hx hxq.le hm hk hs hz
  have dV := layer_drift (by linarith : 3≤x) hxq.le hk (by positivity : (0:ℝ)≤k) hkR
  have dS := layer_drift (by linarith : 3≤x) hxq.le hk
    (by linarith : 0≤(k:ℝ)-1) (by linarith : (k:ℝ)-1≤2)
  have hez := left_central q hx0.ne' m k (by omega)
  have hc := coordinate_drift hqR hx hxq.le hk
    (show 0≤centralW q x m by unfold centralW; positivity) (by simpa only [hez] using hz)
  have cV : |(x^(m-k)*leftPhase q x m-1)/((q:ℝ)-1)-
      (centralW q x m/(q:ℝ)^k-1)/((q:ℝ)-1)|≤2*((q:ℝ)-x) := by
    convert hc using 1
    rw [←hez]
    congr 1
    ring
  have cS : |(x^(m-k)*leftPhase q x m-((q:ℝ)-1)^2-1)/((q:ℝ)-1)-
      (centralW q x m/(q:ℝ)^k-((q:ℝ)-1)^2-1)/((q:ℝ)-1)|≤2*((q:ℝ)-x) := by
    convert cV using 1
    congr 1
    ring
  obtain ⟨fV,fS⟩ := negativeW_trace q x hr m k (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  rw [hb] at fV fS
  constructor
  · exact combine hδ rV eV dV cV fV
  · have rs' : |(2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-2+
        x^(m-k)*leftPhase q x m/(x-1)-
        (x^(m-k)*leftPhase q x m-((q:ℝ)-1)^2-1)/((q:ℝ)-1)|<4*((q:ℝ)-x) := by
      convert rS using 1
      congr 1
      ring
    have ff : (run x (1,1) (negativeW q m k)).1+(run x (1,1) (negativeW q m k)).2=
        (2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-2+x^(m-k)*leftPhase q x m/(x-1)+
        ((q:ℝ)-x)*x^(m-k-1)/2*((1+leftPhase q x m)/(x-1)^2+
          ((k:ℝ)-1-(2*(m:ℝ)-k-1)*leftPhase q x m)/(x-1)) := by rw [fS]; ring
    exact combine hδ rs' eS dS cS ff

theorem negativeU_error {q : ℤ} {x : ℝ} {m k : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hklo : 1≤k) (hk : k≤2)
    (ht : 0≤rightPhase q x m) (hz : x^(m-k+1)*rightPhase q x m≤2*(q:ℝ)) :
    |(run x (1,1) (negativeU q m k)).2-
      (((q:ℝ)-2-centralU q x m/(q:ℝ)^k)/((q:ℝ)-1)+layer q k k)|<(2*(m:ℝ)+7)*((q:ℝ)-x) ∧
    |(run x (1,1) (negativeU q m k)).1+(run x (1,1) (negativeU q m k)).2-
      (-(((q:ℝ)-2)^2+centralU q x m/(q:ℝ)^k)/((q:ℝ)-1)+layer q k ((k:ℝ)-1))|
        <(2*(m:ℝ)+7)*((q:ℝ)-x) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hr : x-1≠0 := ne_of_gt (by linarith : 0<x-1)
  have hδ : 0<(q:ℝ)-x := sub_pos.mpr hxq
  have hkR : (k:ℝ)≤2 := by exact_mod_cast hk
  have hkloR : (1:ℝ)≤k := by exact_mod_cast hklo
  have hz0 : 0≤x^(m-k+1)*rightPhase q x m := mul_nonneg (pow_nonneg hx0.le _) ht
  obtain ⟨_,_,rV,rS⟩ := rational_small hqR hx hxq hz0 hz
  obtain ⟨eV,eS⟩ := right_errors hq hx hxq.le hm hk ht hz
  have dV := layer_drift (by linarith : 3≤x) hxq.le hk (by positivity : (0:ℝ)≤k) hkR
  have dS := layer_drift (by linarith : 3≤x) hxq.le hk
    (by linarith : 0≤(k:ℝ)-1) (by linarith : (k:ℝ)-1≤2)
  have hez := right_central q hx0.ne' m k (by omega)
  have hc := coordinate_drift hqR hx hxq.le hk
    (show 0≤centralU q x m by unfold centralU; positivity) (by simpa only [hez] using hz)
  have cV : |((q:ℝ)-2-x^(m-k+1)*rightPhase q x m)/((q:ℝ)-1)-
      ((q:ℝ)-2-centralU q x m/(q:ℝ)^k)/((q:ℝ)-1)|≤2*((q:ℝ)-x) := by
    convert hc using 1
    rw [←hez,←abs_neg]
    congr 1
    ring
  have cS : |-(((q:ℝ)-2)^2+x^(m-k+1)*rightPhase q x m)/((q:ℝ)-1)-
      -(((q:ℝ)-2)^2+centralU q x m/(q:ℝ)^k)/((q:ℝ)-1)|≤2*((q:ℝ)-x) := by
    convert cV using 1
    congr 1
    ring
  obtain ⟨fV,fS⟩ := negativeU_trace q x hr m k (by omega) (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  rw [hb] at fV fS
  constructor
  · exact combine hδ rV eV dV cV fV
  · have rs' : |(2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-
        x^(m-k+1)*rightPhase q x m/(x-1)-
        -(((q:ℝ)-2)^2+x^(m-k+1)*rightPhase q x m)/((q:ℝ)-1)|<4*((q:ℝ)-x) := by
      convert rS using 1
      congr 1
      ring
    have ff : (run x (1,1) (negativeU q m k)).1+(run x (1,1) (negativeU q m k)).2=
        (2-x)*((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-x^(m-k+1)*rightPhase q x m/(x-1)+
        ((q:ℝ)-x)*x^(m-k)/2*((1-rightPhase q x m)/(x-1)^2+
          ((k:ℝ)-1+(2*(m:ℝ)-k+1)*rightPhase q x m)/(x-1)) := by rw [fS]; ring
    exact combine hδ rs' eS dS cS ff

end ArithmeticTopology.PronicNegativeError
#print axioms ArithmeticTopology.PronicNegativeError.negativeW_error
#print axioms ArithmeticTopology.PronicNegativeError.negativeU_error
