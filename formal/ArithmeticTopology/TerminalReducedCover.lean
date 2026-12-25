import ArithmeticTopology.TerminalReduced00
import ArithmeticTopology.TerminalReduced01
import ArithmeticTopology.TerminalReduced02
import ArithmeticTopology.TerminalReduced03
import ArithmeticTopology.TerminalReduced04
import ArithmeticTopology.TerminalReduced05
import ArithmeticTopology.TerminalReduced06
import ArithmeticTopology.TerminalReduced07
import ArithmeticTopology.TerminalReduced08
import ArithmeticTopology.TerminalReduced09
import ArithmeticTopology.TerminalReduced10
import ArithmeticTopology.TerminalReduced11
import ArithmeticTopology.TerminalReduced12
import ArithmeticTopology.TerminalReduced13
import ArithmeticTopology.TerminalReduced14
import ArithmeticTopology.TerminalReduced15
import ArithmeticTopology.TerminalReduced16
import ArithmeticTopology.TerminalReduced17
import ArithmeticTopology.TerminalReduced18
import ArithmeticTopology.TerminalReduced19
import ArithmeticTopology.TerminalReduced20

noncomputable section
namespace ArithmeticTopology.TerminalFinite
set_option maxHeartbeats 0

private theorem depth4 {q:ℤ} {x:ℝ} (hq:4≤q) (hqu:q≤95)
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^3≤1/2) (hright:1/2≤((q:ℝ)-x)*x^4) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q
  · simpa using band_q4_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q5_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q6_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q7_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q8_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q9_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q10_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q11_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q12_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q13_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q14_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q15_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q16_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q17_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q18_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q19_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q20_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q21_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q22_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q23_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q24_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q25_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q26_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q27_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q28_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q29_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q30_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q31_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q32_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q33_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q34_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q35_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q36_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q37_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q38_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q39_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q40_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q41_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q42_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q43_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q44_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q45_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q46_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q47_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q48_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q49_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q50_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q51_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q52_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q53_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q54_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q55_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q56_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q57_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q58_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q59_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q60_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q61_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q62_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q63_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q64_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q65_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q66_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q67_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q68_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q69_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q70_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q71_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q72_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q73_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q74_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q75_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q76_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q77_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q78_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q79_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q80_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q81_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q82_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q83_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q84_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q85_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q86_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q87_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q88_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q89_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q90_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q91_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q92_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q93_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q94_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q95_m4 (by simpa using hx) (by simpa using hleft) (by simpa using hright)

private theorem depth5 {q:ℤ} {x:ℝ} (hq:4≤q) (hqu:q≤15)
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^4≤1/2) (hright:1/2≤((q:ℝ)-x)*x^5) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q
  · simpa using band_q4_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q5_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q6_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q7_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q8_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q9_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q10_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q11_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q12_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q13_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q14_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q15_m5 (by simpa using hx) (by simpa using hleft) (by simpa using hright)

private theorem depth6 {q:ℤ} {x:ℝ} (hq:4≤q) (hqu:q≤7)
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^5≤1/2) (hright:1/2≤((q:ℝ)-x)*x^6) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q
  · simpa using band_q4_m6 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q5_m6 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q6_m6 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q7_m6 (by simpa using hx) (by simpa using hleft) (by simpa using hright)

private theorem depth7 {q:ℤ} {x:ℝ} (hq:4≤q) (hqu:q≤7)
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^6≤1/2) (hright:1/2≤((q:ℝ)-x)*x^7) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q
  · simpa using band_q4_m7 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q5_m7 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q6_m7 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q7_m7 (by simpa using hx) (by simpa using hleft) (by simpa using hright)

private theorem depth8 {q:ℤ} {x:ℝ} (hq:4≤q) (hqu:q≤7)
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^7≤1/2) (hright:1/2≤((q:ℝ)-x)*x^8) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q
  · simpa using band_q4_m8 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q5_m8 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q6_m8 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q7_m8 (by simpa using hx) (by simpa using hleft) (by simpa using hright)

private theorem depth9 {q:ℤ} {x:ℝ} (hq:4≤q) (hqu:q≤7)
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^8≤1/2) (hright:1/2≤((q:ℝ)-x)*x^9) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q
  · simpa using band_q4_m9 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q5_m9 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q6_m9 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q7_m9 (by simpa using hx) (by simpa using hleft) (by simpa using hright)

private theorem depth10 {q:ℤ} {x:ℝ} (hq:4≤q) (hqu:q≤7)
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^9≤1/2) (hright:1/2≤((q:ℝ)-x)*x^10) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  interval_cases q
  · simpa using band_q4_m10 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q5_m10 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q6_m10 (by simpa using hx) (by simpa using hleft) (by simpa using hright)
  · simpa using band_q7_m10 (by simpa using hx) (by simpa using hleft) (by simpa using hright)

/-- All124 exceptional terminal bands below the improved uniform thresholds. -/
theorem finite_band {q:ℤ} {m:ℕ} {x:ℝ}
    (hcase:(4≤q ∧ q≤95 ∧ m=4) ∨ (4≤q ∧ q≤15 ∧ m=5) ∨
      (4≤q ∧ q≤7 ∧ 6≤m ∧ m≤10))
    (hx:x∈Set.Icc ((q:ℝ)-1/q) q)
    (hleft:((q:ℝ)-x)*x^(m-1)≤1/2) (hright:1/2≤((q:ℝ)-x)*x^m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  rcases hcase with ⟨hq,hqu,rfl⟩|⟨hq,hqu,rfl⟩|⟨hq,hqu,hm,hmu⟩
  · exact depth4 hq hqu hx hleft hright
  · exact depth5 hq hqu hx hleft hright
  · interval_cases m
    · exact depth6 hq hqu hx hleft hright
    · exact depth7 hq hqu hx hleft hright
    · exact depth8 hq hqu hx hleft hright
    · exact depth9 hq hqu hx hleft hright
    · exact depth10 hq hqu hx hleft hright

end ArithmeticTopology.TerminalFinite
#print axioms ArithmeticTopology.TerminalFinite.finite_band
