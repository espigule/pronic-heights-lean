import ArithmeticTopology.HeightSixBand4TreeChunk17
import ArithmeticTopology.AnalyticReturnSchema

namespace ArithmeticTopology.HeightSixBand4
open BivariateInteger LinearHalfplaneCertificate AnalyticReturnSchema HeightSixAnalyticWords
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
noncomputable section

theorem covers {x P V:ℝ} (hl:(47725:ℝ)≤16000*x) (hu:(16000:ℝ)*x≤47984)
    (hp:Holds ⟨1,0,padded sourceP⟩ x P V)
    (hnp:Holds ⟨-1,0,padded sourceP⟩ x P V)
    (hv:Holds ⟨0,1,padded sourceV⟩ x P V)
    (hnv:Holds ⟨0,-1,padded sourceV⟩ x P V) : Covered x P V :=
  node0 hl hu hp hnp hv hnv

end
end ArithmeticTopology.HeightSixBand4
#print axioms ArithmeticTopology.HeightSixBand4.covers
