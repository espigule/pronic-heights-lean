import ArithmeticTopology.PronicLowOuterError
import ArithmeticTopology.PronicOuterCapture
import ArithmeticTopology.PronicLowLimitCapture
import ArithmeticTopology.TraceCellChecker

/-! Actual pronic variable-layer capture in the planar core interior. -/
set_option maxHeartbeats 1200000
noncomputable section
open Set
namespace ArithmeticTopology.PronicLowOuterCapture
open CentralWords PronicParabolicWords PronicOuterWords PronicLowOuterError
open PronicOuterCapture (limiting_trace_interior)
open PronicOuterErrorBounds (leftWord leftWord_admissible)
open PronicOuterThresholds (tau0 sigma0)
open PronicLowOuterThresholds PronicLowLimitCapture

private theorem abs_lt_of_error {a l E R : ℝ} (he : |a-l|<E) (hl : |l|≤R-E) : |a|<R := by
  have h := abs_sub_abs_le_abs_sub a l
  linarith

/-- Every physical left variable layer enters the actual planar core. -/
theorem left_layer_interior {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 4≤q) (hq7 : q≤7)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hj : j+4≤m)
    (hs : 0≤leftPhase q x m)
    (hl : Wlo q≤x^(j+1)*leftPhase q x m)
    (hr : x^(j+1)*leftPhase q x m≤Whi q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq7R : (q:ℝ)≤7 := by exact_mod_cast hq7
  obtain ⟨_,hz,hV,hS⟩ := left_capture hqR hq7R hl hr
  obtain ⟨eV,eS⟩ := left_trace_error hq hx hxq hm hj hs hz.le
  apply limiting_trace_interior (by omega) (by linarith) hxq (leftWord q m j)
    (leftWord_admissible (by omega) m j)
  · exact (abs_lt_of_error eV hV).le
  · exact (abs_lt_of_error eS hS).le

/-- Every physical right variable layer enters the actual planar core. -/
theorem right_layer_interior {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 4≤q) (hq7 : q≤7)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m) (hj : j+3≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hl : Ulo q≤x^(j+1)*rightPhase q x m)
    (hr : x^(j+1)*rightPhase q x m≤Uhi q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq7R : (q:ℝ)≤7 := by exact_mod_cast hq7
  obtain ⟨_,hz,hV,hS⟩ := right_capture hqR hq7R hl hr
  obtain ⟨eV,eS⟩ := right_trace_error hq hx hxq hm hj hs ht hz.le
  apply limiting_trace_interior (by omega) (by linarith) hxq (U q (m+1) j)
    (U_admissible (by omega) (m+1) j)
  · exact (abs_lt_of_error eV hV).le
  · have he : |(run x (1,1) (U q (m+1) j)).1+(run x (1,1) (U q (m+1) j)).2-
        (-((((q:ℝ)-2)^2+x^(j+1)*rightPhase q x m)/((q:ℝ)-1)))|<1/220 := by
      simpa only [sub_neg_eq_add] using eS
    have hl' : |(-((((q:ℝ)-2)^2+x^(j+1)*rightPhase q x m)/((q:ℝ)-1)))|≤sigma0 q-1/220 := by
      simpa only [abs_neg] using hS
    exact (abs_lt_of_error he hl').le

end ArithmeticTopology.PronicLowOuterCapture
#print axioms ArithmeticTopology.PronicLowOuterCapture.left_layer_interior
#print axioms ArithmeticTopology.PronicLowOuterCapture.right_layer_interior
