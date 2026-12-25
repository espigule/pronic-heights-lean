import ArithmeticTopology.ShoulderFinite
import ArithmeticTopology.PronicShoulderSelection

/-! All eight exceptional shoulder certificates in the common physical coordinates. -/
noncomputable section
namespace ArithmeticTopology.PronicFiniteShoulder

theorem interior {q : ℤ} {x : ℝ} (hq : 4≤q) (hq11 : q≤11)
    (hl : (q:ℝ)-1/(q:ℝ)^3≤x) (hr : x≤PronicShoulderSelection.endpoint q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q <;> norm_num [PronicShoulderSelection.endpoint] at hl hr ⊢
  · exact ShoulderFinite.cover_q4 hl hr
  · exact ShoulderFinite.cover_q5 hl hr
  · exact ShoulderFinite.cover_q6 hl hr
  · exact ShoulderFinite.cover_q7 hl hr
  · exact ShoulderFinite.cover_q8 hl hr
  · exact ShoulderFinite.cover_q9 hl hr
  · exact ShoulderFinite.cover_q10 hl hr
  · exact ShoulderFinite.cover_q11 hl hr

end ArithmeticTopology.PronicFiniteShoulder
#print axioms ArithmeticTopology.PronicFiniteShoulder.interior
