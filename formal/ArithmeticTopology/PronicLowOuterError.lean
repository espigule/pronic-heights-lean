import ArithmeticTopology.PronicLowOuterCorrections
import ArithmeticTopology.PronicOuterErrorBounds

set_option maxHeartbeats 1600000
noncomputable section
namespace ArithmeticTopology.PronicLowOuterError
open CentralWords PronicParabolicWords PronicPhaseNormalization PronicOuterWords
open PronicOuterErrorBounds PronicLowOuterCorrections PronicLowTailBounds
open PronicRationalErrors

private theorem envelopes {q x δ M : ℝ} (hq : 4≤q) (hx : q-1/2≤x)
    (hM : 11≤M) (hd0 : 0≤δ) (hd : δ≤1/500000) (hmd : M*δ≤11/500000) :
    δ*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+2*q/((q-1)*(x-1)))+1/225+
      δ*q/(2*x)*(1/(x-1)^2+2*M/(x-1))<1/220 ∧
    δ*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+2*q/((q-1)*(x-1)))+1/225+
      (δ*q/x)*(2*M)/(x-1)<1/220 := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hM0 : 0≤M := by linarith
  have hp : q/x≤2 := le_trans (PronicLowFixedNumerics.ratios hq hx).2.2.2.2.2.2.2.1 (by norm_num)
  have ht : 1/(x-1)≤1/2 := (div_le_iff₀ hr).mpr (by linarith)
  have hq0 : 0≤q := by linarith
  have hrp : 0≤1/(x-1) := by positivity
  have hrat := mul_le_mul_of_nonneg_left (PronicLowFixedNumerics.rational_coefficient hq hx).le hd0
  have hleft : δ*q/(2*x)*(1/(x-1)^2+2*M/(x-1))≤2*M*δ := by
    calc
      _ = δ*(q/x)/2*((1/(x-1))^2+2*M*(1/(x-1))) := by
        simp only [div_eq_mul_inv,mul_inv_rev,←inv_pow]; ring
      _ ≤ δ*2/2*((1/2:ℝ)^2+2*M*(1/2)) := by gcongr
      _ ≤ _ := by nlinarith
  have hright : (δ*q/x)*(2*M)/(x-1)≤2*M*δ := by
    calc
      _ = δ*(q/x)*(2*M)*(1/(x-1)) := by ring
      _ ≤ δ*2*(2*M)*(1/2) := by gcongr
      _ = _ := by ring
  constructor <;> nlinarith

private theorem abs_trace_split (a c l : ℝ) : |a+c-l|≤|a-l|+|c| := by
  convert abs_add (a-l) c using 1
  congr 1
  ring

/-- Every genuine left variable layer with offset at least three has
uniform uncorrected trace error below1/220, for all q>=4,m>=11. -/
theorem left_trace_error {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hj : j+4≤m)
    (hs : 0≤leftPhase q x m) (hz : x^(j+1)*leftPhase q x m≤q) :
    let z := x^(j+1)*leftPhase q x m
    |(run x (1,1) (leftWord q m j)).2-(z-1)/((q:ℝ)-1)|<1/220 ∧
    |(run x (1,1) (leftWord q m j)).1+(run x (1,1) (leftWord q m j)).2-
      (z-(((q:ℝ)-1)^2+1))/((q:ℝ)-1)|<1/220 := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hδ : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hz0 : 0≤x^(j+1)*leftPhase q x m := mul_nonneg (by positivity) hs
  have hz2 : x^(j+1)*leftPhase q x m≤2*(q:ℝ) := by linarith
  obtain ⟨hd,hmd,hclose⟩ := deep_displacement hq hx hxq hm hs
  have hxclose : 3999/1000≤x := by linarith
  have hphase : leftPhase q x m=1-2*((q:ℝ)-x)*x^(m-1) := by dsimp [leftPhase,phase]; ring
  obtain ⟨cV,cS⟩ := left_corrections hxclose hj hδ hs hphase hz
  obtain ⟨rV,rS,_,_⟩ := rational_trace_errors (by linarith : (2:ℝ)≤q) hx1 hxq hz0 hz2
  have he := (envelopes hqR hx hmR hδ hd hmd).1
  obtain ⟨wV,wS⟩ := leftWord_trace q x (by linarith) m j (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  have hra : 0≤((q:ℝ)-1)/(x-1) := div_nonneg (by linarith) (by linarith)
  dsimp only
  constructor
  · rw [wV,hb]
    have ha := abs_trace_split
      (((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-1+x^(j+1)*leftPhase q x m/(x-1))
      (((q:ℝ)-x)*x^j/2*((1+leftPhase q x m)/(x-1)^2+
        ((m:ℝ)-j-1-((m:ℝ)+j-1)*leftPhase q x m)/(x-1)))
      ((x^(j+1)*leftPhase q x m-1)/((q:ℝ)-1))
    have hadd := mul_nonneg hδ hra
    nlinarith
  · rw [wS,hb]
    have rS' : |(2-x)*(((q:ℝ)-1)*((q:ℝ)-2))/(x-1)^2-2+
        x^(j+1)*leftPhase q x m/(x-1)-
        (x^(j+1)*leftPhase q x m-(((q:ℝ)-1)^2+1))/((q:ℝ)-1)|≤
        ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+((q:ℝ)-1)/(x-1)+
          2*(q:ℝ)/(((q:ℝ)-1)*(x-1))) := by simpa only [mul_assoc] using rS
    exact lt_of_le_of_lt (le_trans (abs_trace_split _ _ _) (add_le_add rS' cS)) (by nlinarith)

/-- The right variable layers satisfy the same actual1/220 bound, with
positivity preserving the cancellation in their nonlinear terms. -/
theorem right_trace_error {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hj : j+3≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hz : x^(j+1)*rightPhase q x m≤2*(q:ℝ)) :
    let z := x^(j+1)*rightPhase q x m
    |(run x (1,1) (U q (m+1) j)).2-((q:ℝ)-2-z)/((q:ℝ)-1)|<1/220 ∧
    |(run x (1,1) (U q (m+1) j)).1+(run x (1,1) (U q (m+1) j)).2+
      (((q:ℝ)-2)^2+z)/((q:ℝ)-1)|<1/220 := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hx0 : 0<x := by linarith
  have hx1 : 1<x := by linarith
  have hδ : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hz0 : 0≤x^(j+1)*rightPhase q x m := mul_nonneg (by positivity) ht
  obtain ⟨hd,hmd,hclose⟩ := deep_displacement hq hx hxq hm hs
  have hxclose : 3999/1000≤x := by linarith
  have hphase : rightPhase q x m=2*((q:ℝ)-x)*x^m-1 := by dsimp [rightPhase,phase]; ring
  obtain ⟨cV,cS⟩ := right_corrections hxclose hm hj hδ ht hphase hz
  obtain ⟨_,_,rV,rS⟩ := rational_trace_errors (by linarith : (2:ℝ)≤q) hx1 hxq hz0 hz
  have he := (envelopes hqR hx hmR hδ hd hmd).2
  obtain ⟨wV,wS⟩ := U_trace q x (by linarith) m j (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  have hra : 0≤((q:ℝ)-1)/(x-1) := div_nonneg (by linarith) (by linarith)
  dsimp only
  constructor
  · rw [wV,hb]
    have ha := abs_trace_split
      (((q:ℝ)-1)*((q:ℝ)-2)/(x-1)^2-x^(j+1)*rightPhase q x m/(x-1))
      (((q:ℝ)-x)*x^j/2*((1-rightPhase q x m)/(x-1)^2+
        ((m:ℝ)-j+((m:ℝ)+j)*rightPhase q x m)/(x-1)))
      (((q:ℝ)-2-x^(j+1)*rightPhase q x m)/((q:ℝ)-1))
    have hadd := mul_nonneg hδ hra
    nlinarith
  · rw [wS,hb]
    have rS' : |(2-x)*(((q:ℝ)-1)*((q:ℝ)-2))/(x-1)^2-
        x^(j+1)*rightPhase q x m/(x-1)+
        (((q:ℝ)-2)^2+x^(j+1)*rightPhase q x m)/((q:ℝ)-1)|≤
        ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+((q:ℝ)-1)/(x-1)+
          2*(q:ℝ)/(((q:ℝ)-1)*(x-1))) := by simpa only [mul_assoc] using rS
    have ha : ∀a c l:ℝ, |a+c+l|≤|a+l|+|c| := by
      intro a c l
      convert abs_add (a+l) c using 1
      congr 1
      ring
    exact lt_of_le_of_lt (le_trans (ha _ _ _) (add_le_add rS' cS)) (by nlinarith)

end ArithmeticTopology.PronicLowOuterError
#print axioms ArithmeticTopology.PronicLowOuterError.left_trace_error
#print axioms ArithmeticTopology.PronicLowOuterError.right_trace_error
