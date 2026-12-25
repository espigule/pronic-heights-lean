import ArithmeticTopology.PronicExteriorPartition
import ArithmeticTopology.CompactResidualFinite
import ArithmeticTopology.Jq2Cover
import ArithmeticTopology.Jq3Cover

/-! The six short words and both fully certified residual windows cover
the entire nonterminal exterior interval. -/
noncomputable section
namespace ArithmeticTopology.PronicCompactInterior

/-- The second residual interval, including all finite exceptional orders. -/
theorem second_residual {q : ℤ} {x : ℝ} (hq : 4≤q) (hx : 1<x) (hxq : x<q)
    (hl : (q:ℝ)-1/(2*(q:ℝ))-3/(4*(q:ℝ)^3)≤x)
    (hr : x≤(q:ℝ)-1/(2*(q:ℝ))+3/(4*(q:ℝ)^3)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  by_cases hq43 : q≤43
  · exact CompactResidualFinite.jq2 hq hq43 hl hr
  have hqR : (0:ℝ)<q := by exact_mod_cast (show (0:ℤ)<q by omega)
  have hc : 0<(q:ℝ)^3 := by positivity
  apply Jq2Cover.residual_window (by omega) hx hxq
  · have he : ((q:ℝ)-1/(2*(q:ℝ))+3/(4*(q:ℝ)^3)-x)*(q:ℝ)^3=
        Jq2Capture.phase q x+3/4 := by
      unfold Jq2Capture.phase
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hc.le]
  · have he : (x-((q:ℝ)-1/(2*(q:ℝ))-3/(4*(q:ℝ)^3)))*(q:ℝ)^3=
        3/4-Jq2Capture.phase q x := by
      unfold Jq2Capture.phase
      field_simp
      ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) hc.le]

/-- Actual planar interior throughout the closed compact exterior window. -/
theorem interior {q : ℤ} {x : ℝ} (hq : 4≤q) (hx : 1<x) (hxq : x<q)
    (hl : (q:ℝ)-1/(q:ℝ)≤x) (hr : x≤(q:ℝ)-1/(q:ℝ)^3) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  rcases PronicExteriorPartition.compact_alternatives hq hx hxq hl hr with hc | ⟨h0,h1⟩ | ⟨h0,h1⟩
  · exact hc
  · exact second_residual hq hx hxq h0 h1
  · exact Jq3Cover.residual_window hq hx hxq h0 h1

end ArithmeticTopology.PronicCompactInterior
#print axioms ArithmeticTopology.PronicCompactInterior.second_residual
#print axioms ArithmeticTopology.PronicCompactInterior.interior
