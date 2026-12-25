import ArithmeticTopology.DeepEscapeChecker

namespace ArithmeticTopology.HeightTwoExclusionCell016
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def arc : Arc := ⟨2500/1359,39/20,0,0⟩
def cell : DeepEscapeChecker.Cell := ⟨1/16,1/8,14,(.branch (1) 2 ![(.leaf 2),(.branch (1) 2 ![(.branch (-1) 4 ![(.branch (-1) 4 ![(.branch (-1) 4 ![(.branch (-1) 4 ![(.branch (-2) 5 ![(.branch (-2) 5 ![(.branch (-2) 5 ![(.branch (-2) 5 ![(.branch (-2) 5 ![(.branch (-2) 5 ![(.branch (-2) 4 ![(.branch (-2) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-2) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-2) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-2) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-2) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-2) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-2) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-2) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-2) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-2) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-2) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-2) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)])])])⟩
theorem checked : DeepEscapeChecker.cellCheck 2 arc cell=true := by decide +kernel
end ArithmeticTopology.HeightTwoExclusionCell016
#print axioms ArithmeticTopology.HeightTwoExclusionCell016.checked
