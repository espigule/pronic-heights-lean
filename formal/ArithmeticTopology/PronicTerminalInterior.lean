import ArithmeticTopology.PronicTerminalReduction
import ArithmeticTopology.PronicShoulderInterior
import ArithmeticTopology.PronicAnalyticBands
import ArithmeticTopology.PronicLowBandInterior
import ArithmeticTopology.TerminalReducedCover

/-! Complete actual pronic-core entry in every terminal parameter band. -/
noncomputable section
namespace ArithmeticTopology.PronicTerminalInterior

theorem interior {q : ℤ} {x : ℝ} (hq : 4≤q)
    (hl : (q:ℝ)-1/(q:ℝ)^3≤x) (hxq : x<q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hx,hx1,hphysical⟩ := PronicTerminalReduction.physical_bounds hqR hl hxq.le
  rcases PronicTerminalReduction.shoulder_or_band hq hl hxq with hshoulder|⟨m,hm,hprev,hnext,hs,ht⟩
  · exact PronicShoulderInterior.interior hq hx1 hxq hl hshoulder
  · rcases PronicTerminalReduction.ranges hq hm with
      ⟨horder,hdepth⟩|⟨horder,hdepth⟩|⟨horder,hdepth⟩|⟨horder,hdepth⟩|hfinite|hfinite|hfinite
    · exact PronicAnalyticBands.depth4 horder hx hxq hdepth hs ht
    · exact PronicAnalyticBands.depth5 horder hx hxq hdepth hs ht
    · exact PronicAnalyticBands.depth6 horder hx hxq hdepth hs ht
    · exact PronicLowBandInterior.band hq horder hx hxq hdepth hs ht
    · exact TerminalFinite.finite_band (Or.inl ⟨hq,hfinite.2,hfinite.1⟩) hphysical hprev hnext
    · exact TerminalFinite.finite_band (Or.inr (Or.inl ⟨hq,hfinite.2,hfinite.1⟩)) hphysical hprev hnext
    · exact TerminalFinite.finite_band (Or.inr (Or.inr ⟨hq,hfinite.2.2,hfinite.1,hfinite.2.1⟩)) hphysical hprev hnext

end ArithmeticTopology.PronicTerminalInterior
#print axioms ArithmeticTopology.PronicTerminalInterior.interior
