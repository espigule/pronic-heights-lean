import ArithmeticTopology.ShortWordCapture

noncomputable section
namespace ArithmeticTopology.ShortWordIntervals
open ShortWordMargins ShortWordCapture

private theorem interpolate {l r y : ℝ} (hl : l≤y) (hr : y≤r) :
    ∃t:ℝ,0≤t ∧ t≤1 ∧ l+(r-l)*t=y := by
  by_cases he : l=r
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  have hw : 0<r-l := by have hh : l≤r := hl.trans hr; exact sub_pos.mpr (lt_of_le_of_ne hh he)
  refine ⟨(y-l)/(r-l),div_nonneg (by linarith) hw.le,?_,?_⟩
  · exact (div_le_one hw).mpr (by linarith)
  · field_simp [hw.ne']

/-- The complete closed parameter interval for the actual A2 word
lies in the planar core interior. -/
theorem interval_A2 {q:ℤ} {x:ℝ} (hq:4≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerA2 q≤(q:ℝ)-x) (hr:(q:ℝ)-x≤upperA2 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have he : coordA2 q t=x := by unfold coordA2; linarith
  have H := capture_A2 hq ht0 ht1 (he.symm ▸ hx) (he.symm ▸ hxq)
  rwa [he] at H

/-- The complete closed parameter interval for the actual B2 word
lies in the planar core interior. -/
theorem interval_B2 {q:ℤ} {x:ℝ} (hq:4≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerB2 q≤(q:ℝ)-x) (hr:(q:ℝ)-x≤upperB2 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have he : coordB2 q t=x := by unfold coordB2; linarith
  have H := capture_B2 hq ht0 ht1 (he.symm ▸ hx) (he.symm ▸ hxq)
  rwa [he] at H

/-- The complete closed parameter interval for the actual A3 word
lies in the planar core interior. -/
theorem interval_A3 {q:ℤ} {x:ℝ} (hq:4≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerA3 q≤(q:ℝ)-x) (hr:(q:ℝ)-x≤upperA3 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have he : coordA3 q t=x := by unfold coordA3; linarith
  have H := capture_A3 hq ht0 ht1 (he.symm ▸ hx) (he.symm ▸ hxq)
  rwa [he] at H

/-- The complete closed parameter interval for the actual B3 word
lies in the planar core interior. -/
theorem interval_B3 {q:ℤ} {x:ℝ} (hq:4≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerB3 q≤(q:ℝ)-x) (hr:(q:ℝ)-x≤upperB3 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have he : coordB3 q t=x := by unfold coordB3; linarith
  have H := capture_B3 hq ht0 ht1 (he.symm ▸ hx) (he.symm ▸ hxq)
  rwa [he] at H

/-- The complete closed parameter interval for the actual L3 word
lies in the planar core interior. -/
theorem interval_L3 {q:ℤ} {x:ℝ} (hq:4≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerL3 q≤(q:ℝ)-x) (hr:(q:ℝ)-x≤upperL3 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have he : coordL3 q t=x := by unfold coordL3; linarith
  have H := capture_L3 hq ht0 ht1 (he.symm ▸ hx) (he.symm ▸ hxq)
  rwa [he] at H

/-- The complete closed parameter interval for the actual U3 word
lies in the planar core interior. -/
theorem interval_U3 {q:ℤ} {x:ℝ} (hq:4≤q) (hx:1<x) (hxq:x<(q:ℝ))
    (hl:lowerU3 q≤(q:ℝ)-x) (hr:(q:ℝ)-x≤upperU3 q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  obtain ⟨t,ht0,ht1,ht⟩ := interpolate hl hr
  have he : coordU3 q t=x := by unfold coordU3; linarith
  have H := capture_U3 hq ht0 ht1 (he.symm ▸ hx) (he.symm ▸ hxq)
  rwa [he] at H

end ArithmeticTopology.ShortWordIntervals
#print axioms ArithmeticTopology.ShortWordIntervals.interval_A2
#print axioms ArithmeticTopology.ShortWordIntervals.interval_B2
#print axioms ArithmeticTopology.ShortWordIntervals.interval_A3
#print axioms ArithmeticTopology.ShortWordIntervals.interval_B3
#print axioms ArithmeticTopology.ShortWordIntervals.interval_L3
#print axioms ArithmeticTopology.ShortWordIntervals.interval_U3
