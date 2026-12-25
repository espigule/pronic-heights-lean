import ArithmeticTopology.PronicOuterErrorBounds
import ArithmeticTopology.PronicLimitCapture
import ArithmeticTopology.TraceCellChecker

/-! Actual pronic variable-layer capture in the planar core interior. -/
set_option maxHeartbeats 1200000
noncomputable section
open Set
namespace ArithmeticTopology.PronicOuterCapture
open CentralWords PronicParabolicWords PronicOuterWords PronicOuterErrorBounds
open PronicOuterThresholds PronicLimitCapture

/-- Limiting trace radii imply the actual parameter-persistence hypotheses. -/
theorem limiting_trace_interior {q : ℤ} {x : ℝ} (hq : 4≤q) (hx : 1<x)
    (hxq : x≤q) (word : List ℤ) (hadm : ∀d∈word,|d|≤q*(q-1))
    (hV : |(run x (1,1) word).2|≤tau0 q)
    (hS : |(run x (1,1) word).1+(run x (1,1) word).2|≤sigma0 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  let H : ℕ := (q*(q-1)).toNat
  have hHZ : (H:ℤ)=q*(q-1) := Int.toNat_of_nonneg (by nlinarith)
  have hHR : (H:ℝ)=(q:ℝ)*((q:ℝ)-1) := by exact_mod_cast hHZ
  have hhZ : (1:ℤ)≤H := by rw [hHZ]; nlinarith
  have hh : 1≤H := by exact_mod_cast hhZ
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hsq : x^2≤(q:ℝ)^2 := pow_le_pow_left₀ hx0.le hxq 2
  have hroom : x^2+2*x<2*(H:ℝ)+1 := by
    rw [hHR]
    have hp : 0≤(q:ℝ)*((q:ℝ)-4) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  obtain ⟨ht,hσ⟩ := radii_dominate (by linarith : (3:ℝ)≤q) hx0 hxq hHR
  rw [←hHZ]
  exact TraceCellChecker.word_trace_interior hx H hh hroom word
    (by simpa only [hHZ] using hadm) (le_trans hV ht) (le_trans hS hσ)

private theorem abs_lt_of_error {a l E R : ℝ} (he : |a-l|<E) (hl : |l|≤R-E) : |a|<R := by
  have h := abs_sub_abs_le_abs_sub a l
  linarith

/-- Every physical left variable layer enters the actual planar core. -/
theorem left_layer_interior {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 4≤m) (hj : j+2≤m)
    (hs : 0≤leftPhase q x m)
    (hl : Wlo q≤x^(j+1)*leftPhase q x m)
    (hr : x^(j+1)*leftPhase q x m≤Whi q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨_,hz,hV,hS⟩ := left_capture hqR hl hr
  obtain ⟨eV,eS⟩ := left_trace_error hq hx hxq hm hj hs hz.le
  apply limiting_trace_interior (by omega) (by linarith) hxq (leftWord q m j)
    (leftWord_admissible (by omega) m j)
  · exact (abs_lt_of_error eV hV).le
  · exact (abs_lt_of_error eS hS).le

/-- Every physical right variable layer enters the actual planar core. -/
theorem right_layer_interior {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 4≤m) (hj : j+1≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hl : Ulo q≤x^(j+1)*rightPhase q x m)
    (hr : x^(j+1)*rightPhase q x m≤Uhi q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨_,hz,hV,hS⟩ := right_capture hqR hl hr
  obtain ⟨eV,eS⟩ := right_trace_error hq hx hxq hm hj hs ht hz.le
  apply limiting_trace_interior (by omega) (by linarith) hxq (U q (m+1) j)
    (U_admissible (by omega) (m+1) j)
  · exact (abs_lt_of_error eV hV).le
  · have he : |(run x (1,1) (U q (m+1) j)).1+(run x (1,1) (U q (m+1) j)).2-
        (-((((q:ℝ)-2)^2+x^(j+1)*rightPhase q x m)/((q:ℝ)-1)))|<1/(5*(q:ℝ)) := by
      simpa only [sub_neg_eq_add] using eS
    have hl' : |(-((((q:ℝ)-2)^2+x^(j+1)*rightPhase q x m)/((q:ℝ)-1)))|≤sigma0 q-1/(5*(q:ℝ)) := by
      simpa only [abs_neg] using hS
    exact (abs_lt_of_error he hl').le

end ArithmeticTopology.PronicOuterCapture
#print axioms ArithmeticTopology.PronicOuterCapture.limiting_trace_interior
#print axioms ArithmeticTopology.PronicOuterCapture.left_layer_interior
#print axioms ArithmeticTopology.PronicOuterCapture.right_layer_interior
