import ArithmeticTopology.ResidualFiniteM2Small
import ArithmeticTopology.ResidualFiniteM2Large
import ArithmeticTopology.ResidualFiniteM3

noncomputable section
namespace ArithmeticTopology.CompactResidualFinite
open ResidualFinite

/-- The full second residual window for every exceptional integer order. -/
theorem jq2 {q:ℤ} {x:ℝ} (hq:4≤q) (hq':q≤43)
    (hl:(q:ℝ)-1/(2*q)-3/(4*q^3)≤x)
    (hr:x≤(q:ℝ)-1/(2*q)+3/(4*q^3)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q <;> norm_num at hl hr ⊢
  · exact cover_q4_m2 hl hr
  · exact cover_q5_m2 hl hr
  · exact cover_q6_m2 hl hr
  · exact cover_q7_m2 hl hr
  · exact cover_q8_m2 hl hr
  · exact cover_q9_m2 hl hr
  · exact cover_q10_m2 hl hr
  · exact cover_q11_m2 hl hr
  · exact cover_q12_m2 hl hr
  · exact cover_q13_m2 hl hr
  · exact cover_q14_m2 hl hr
  · exact cover_q15_m2 hl hr
  · exact cover_q16_m2 hl hr
  · exact cover_q17_m2 hl hr
  · exact cover_q18_m2 hl hr
  · exact cover_q19_m2 hl hr
  · exact cover_q20_m2 hl hr
  · exact cover_q21_m2 hl hr
  · exact cover_q22_m2 hl hr
  · exact cover_q23_m2 hl hr
  · exact cover_q24_m2 hl hr
  · exact cover_q25_m2 hl hr
  · exact cover_q26_m2 hl hr
  · exact cover_q27_m2 hl hr
  · exact cover_q28_m2 hl hr
  · exact cover_q29_m2 hl hr
  · exact cover_q30_m2 hl hr
  · exact cover_q31_m2 hl hr
  · exact cover_q32_m2 hl hr
  · exact cover_q33_m2 hl hr
  · exact cover_q34_m2 hl hr
  · exact cover_q35_m2 hl hr
  · exact cover_q36_m2 hl hr
  · exact cover_q37_m2 hl hr
  · exact cover_q38_m2 hl hr
  · exact cover_q39_m2 hl hr
  · exact cover_q40_m2 hl hr
  · exact cover_q41_m2 hl hr
  · exact cover_q42_m2 hl hr
  · exact cover_q43_m2 hl hr

/-- All finite exceptions in the third residual window, at their original exact endpoints. -/
theorem jq3 {q:ℤ} {x:ℝ}
    (hq:q∈([4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 21, 23]:List ℤ))
    (hl:(q:ℝ)-1/(2*q^2)-1/(2*q^3)≤x)
    (hr:x≤(q:ℝ)-1/(2*q^2)+1/(3*q^3)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num at hl hr ⊢
  · exact cover_q4_m3 hl hr
  · exact cover_q5_m3 hl hr
  · exact cover_q6_m3 hl hr
  · exact cover_q7_m3 hl hr
  · exact cover_q8_m3 hl hr
  · exact cover_q9_m3 hl hr
  · exact cover_q10_m3 hl hr
  · exact cover_q11_m3 hl hr
  · exact cover_q13_m3 hl hr
  · exact cover_q15_m3 hl hr
  · exact cover_q17_m3 hl hr
  · exact cover_q19_m3 hl hr
  · exact cover_q21_m3 hl hr
  · exact cover_q23_m3 hl hr

end ArithmeticTopology.CompactResidualFinite
#print axioms ArithmeticTopology.CompactResidualFinite.jq2
#print axioms ArithmeticTopology.CompactResidualFinite.jq3
