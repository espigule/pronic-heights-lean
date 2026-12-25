import ArithmeticTopology.HeightSixBand0Tree
import ArithmeticTopology.HeightSixBand1Tree
import ArithmeticTopology.HeightSixBand2Tree
import ArithmeticTopology.HeightSixBand3Tree
import ArithmeticTopology.HeightSixBand4Tree
import ArithmeticTopology.HeightSixAnalyticSchemaBridge

/-! Five exact closed bands cover the entire manuscript interval. All source
states in the actual trimmed rectangle have a legal nonempty return word of
length at most seven, with the literal uniform square buffer10^-6. -/
noncomputable section
namespace ArithmeticTopology.HeightSixAnalyticCover
open HeightSixAnalyticWords AnalyticReturnSchema HeightSixJetPerturbation

theorem rectangle_covered {x:ℝ} (hl:(137:ℝ)/50≤x) (hu:x≤(2999:ℝ)/1000)
    {s:ℝ×ℝ} (hs:s∈K x) : Covered x (denom x*s.1) (denom x*s.2) := by
  obtain ⟨hp,hnp,hv,hnv⟩:=source_holds (by linarith) hs
  by_cases h0:x≤(5739:ℝ)/2000
  · exact HeightSixBand0.covers (by linarith) (by linarith) hp hnp hv hnv
  by_cases h1:x≤(11737:ℝ)/4000
  · exact HeightSixBand1.covers (by linarith) (by linarith) hp hnp hv hnv
  by_cases h2:x≤(23733:ℝ)/8000
  · exact HeightSixBand2.covers (by linarith) (by linarith) hp hnp hv hnv
  by_cases h3:x≤(1909:ℝ)/640
  · exact HeightSixBand3.covers (by linarith) (by linarith) hp hnp hv hnv
  exact HeightSixBand4.covers (by linarith) (by linarith) hp hnp hv hnv

theorem short_returns {x:ℝ} (hl:(137:ℝ)/50≤x) (hu:x≤(2999:ℝ)/1000)
    (s:ℝ×ℝ) (hs:s∈K x) :
    ∃ds:List ℤ, (∀d∈ds,|d|≤6) ∧ 0<ds.length ∧ ds.length≤7 ∧
      ∀t:ℝ×ℝ, close (1/1000000) t
        (InvariantOrbits.run (fun d:ℤ=>InvariantOrbits.realStep x (d:ℝ)) ds s) → t∈K x :=
  covered_returns (by linarith) s (rectangle_covered hl hu hs)

end ArithmeticTopology.HeightSixAnalyticCover
#print axioms ArithmeticTopology.HeightSixAnalyticCover.rectangle_covered
#print axioms ArithmeticTopology.HeightSixAnalyticCover.short_returns
