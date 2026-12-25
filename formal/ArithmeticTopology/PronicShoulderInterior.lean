import ArithmeticTopology.ShoulderCapture
import ArithmeticTopology.PronicFiniteShoulder

/-! Every initial pronic shoulder enters the actual planar core. -/
noncomputable section
namespace ArithmeticTopology.PronicShoulderInterior
open ShoulderMargins ShoulderCapture

private theorem phase_cover {q : ℤ} {x : ℝ} (hq : 12≤q) (hx : 1<x) (hxq : x<(q:ℝ))
    (hl : lowerU44 q≤phase q x) (hr : phase q x≤1) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (12:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  by_cases h0 : lowerU40 q≤phase q x
  · exact capture_U40 hq hx hxq h0 (by simpa only [upperU40] using hr)
  by_cases h1 : lowerU41 q≤phase q x
  · apply capture_U41 hq hx hxq h1
    have hc : lowerU40 (q:ℝ)≤upperU41 q := by
      dsimp [lowerU40,upperU41]
      exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
    exact (le_of_lt (lt_of_not_ge h0)).trans hc
  by_cases h2 : lowerU42 q≤phase q x
  · apply capture_U42 hq hx hxq h2
    have hc : lowerU41 (q:ℝ)≤upperU42 q := by
      dsimp [lowerU41,upperU42]
      exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
    exact (le_of_lt (lt_of_not_ge h1)).trans hc
  by_cases h3 : lowerU43 q≤phase q x
  · apply capture_U43 hq hx hxq h3
    have hc : lowerU42 (q:ℝ)≤upperU43 q := by
      dsimp [lowerU42,upperU43]
      exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _
    exact (le_of_lt (lt_of_not_ge h2)).trans hc
  · exact capture_U44 hq hx hxq hl
      (by simpa only [upperU44,lowerU43] using (le_of_lt (lt_of_not_ge h3)))

/-- The five actual symbolic words cover the complete rational shoulder
for every integer order at least twelve. -/
theorem symbolic {q : ℤ} {x : ℝ} (hq : 12≤q) (hx : 1<x) (hxq : x<(q:ℝ))
    (hl : (q:ℝ)-1/(q:ℝ)^3≤x) (hr : x≤PronicShoulderSelection.endpoint q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (12:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have hp : 0<(q:ℝ)^3 := by positivity
  apply phase_cover hq hx hxq
  · have he : (PronicShoulderSelection.endpoint q-x)*(q:ℝ)^3=phase q x-lowerU44 q := by
      dsimp [PronicShoulderSelection.endpoint,phase,lowerU44]
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hp.le]
  · have he : (x-((q:ℝ)-1/(q:ℝ)^3))*(q:ℝ)^3=1-phase q x := by
      unfold phase
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hp.le]

/-- The finite exceptional cases and uniform symbolic cells leave no
initial-band exception at any pronic order q>=4. -/
theorem interior {q : ℤ} {x : ℝ} (hq : 4≤q) (hx : 1<x) (hxq : x<(q:ℝ))
    (hl : (q:ℝ)-1/(q:ℝ)^3≤x) (hr : x≤PronicShoulderSelection.endpoint q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  by_cases hq11 : q≤11
  · exact PronicFiniteShoulder.interior hq hq11 hl hr
  · exact symbolic (by omega) hx hxq hl hr

end ArithmeticTopology.PronicShoulderInterior
#print axioms ArithmeticTopology.PronicShoulderInterior.symbolic
#print axioms ArithmeticTopology.PronicShoulderInterior.interior
