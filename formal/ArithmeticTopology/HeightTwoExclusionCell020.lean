import ArithmeticTopology.DeepEscapeChecker

namespace ArithmeticTopology.HeightTwoExclusionCell020
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def arc : Arc := ⟨2500/1359,39/20,0,0⟩
def cell : DeepEscapeChecker.Cell := ⟨3/4,1,5,(.branch (2) 1 ![(.branch (2) 1 ![(.branch (-2) 4 ![(.branch (-2) 3 ![(.branch (-2) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)])])])⟩
theorem checked : DeepEscapeChecker.cellCheck 2 arc cell=true := by decide +kernel
end ArithmeticTopology.HeightTwoExclusionCell020
#print axioms ArithmeticTopology.HeightTwoExclusionCell020.checked
