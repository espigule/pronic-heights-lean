import ArithmeticTopology.CompactBandCover00
import ArithmeticTopology.CompactBandCover01
import ArithmeticTopology.CompactBandCover02
import ArithmeticTopology.CompactBandCover03
import ArithmeticTopology.CompactBandCover04
import ArithmeticTopology.CompactBandCover05
import ArithmeticTopology.CompactBandCover06
import ArithmeticTopology.CompactBandCover07
import ArithmeticTopology.CompactBandCover08
import ArithmeticTopology.CompactBandOrbit

noncomputable section
namespace ArithmeticTopology.CompactBandCone
open CentralWords TerminalRenewal TerminalWedge TerminalBounds ConeWords

/-- The concrete nineteen-word, nine-band cover proves the full variable-cone
return condition for every real parameter in the entire compact interval. -/
theorem coneReturnAt {x : ℝ} (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ (2999:ℝ)/1000) :
    CompactBandReturns.ConeReturnAt x := by
  intro u w hu hw hwu hs
  by_cases h0 : x ≤ ((5739:ℝ)/2000)
  · exact CompactBand00.return_band (by linarith) h0 hu hw hwu hs
  by_cases h1 : x ≤ ((11737:ℝ)/4000)
  · exact CompactBand01.return_band (by linarith) h1 hu hw hwu hs
  by_cases h2 : x ≤ ((23733:ℝ)/8000)
  · exact CompactBand02.return_band (by linarith) h2 hu hw hwu hs
  by_cases h3 : x ≤ ((1909:ℝ)/640)
  · exact CompactBand03.return_band (by linarith) h3 hu hw hwu hs
  by_cases h4 : x ≤ ((95709:ℝ)/32000)
  · exact CompactBand04.return_band (by linarith) h4 hu hw hwu hs
  by_cases h5 : x ≤ ((191677:ℝ)/64000)
  · exact CompactBand05.return_band (by linarith) h5 hu hw hwu hs
  by_cases h6 : x ≤ ((383613:ℝ)/128000)
  · exact CompactBand06.return_band (by linarith) h6 hu hw hwu hs
  by_cases h7 : x ≤ ((153497:ℝ)/51200)
  · exact CompactBand07.return_band (by linarith) h7 hu hw hwu hs
  exact CompactBand08.return_band (by linarith) hr hu hw hwu hs

/-- Every point of the actual closed moving rectangle has a single infinite
height-six digit orbit, with every state uniformly bounded. -/
theorem rectangle_bounded_orbit {x : ℝ} (hl : (137:ℝ)/50 ≤ x)
    (hr : x ≤ (2999:ℝ)/1000) (s : ℝ × ℝ) (hs : rectangle x s) :
    ∃ states : ℕ → ℝ × ℝ, ∃ digits : ℕ → ℤ,
      states 0 = s ∧ (∀ n, bounded 32658 (states n)) ∧
      (∀ n, -6 ≤ digits n ∧ digits n ≤ 6) ∧
      ∀ n, states (n+1) = step x (states n) (digits n) :=
  CompactBandOrbit.rectangle_bounded_orbit hl (by linarith) (coneReturnAt hl hr) s hs

end ArithmeticTopology.CompactBandCone
#print axioms ArithmeticTopology.CompactBandCone.coneReturnAt
#print axioms ArithmeticTopology.CompactBandCone.rectangle_bounded_orbit
