import ArithmeticTopology.DeepEscapeChecker

namespace ArithmeticTopology.BinarySeparatorArc8
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨749/500,749/500,1/4000,0⟩
def cell0_0 : DeepEscapeChecker.Cell := ⟨0,1,14,(.branch (-1) 3 ![(.leaf 2),(.leaf 2),(.branch (0) 2 ![(.leaf 2),(.branch (0) 2 ![(.branch (1) 1 ![(.branch (0) 2 ![(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)])])]),(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (1) 1 ![(.branch (-1) 3 ![(.branch (0) 2 ![(.branch (-1) 3 ![(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)])])]),(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (0) 2 ![(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (1) 1 ![(.branch (-1) 3 ![(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (-1) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3)]),(.branch (-1) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-1) 2 ![(.leaf 3),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)])]),(.branch (-1) 3 ![(.branch (-1) 3 ![(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-1) 1 ![(.leaf 3)]),(.leaf 3)]),(.branch (-1) 2 ![(.leaf 3),(.leaf 3)])])])])])⟩
theorem cell0_0_check : DeepEscapeChecker.cellCheck 1 arc0 cell0_0=true := by decide +kernel
def cells0 : List DeepEscapeChecker.Cell := [cell0_0]
theorem arc0_checks : cells0.all (DeepEscapeChecker.cellCheck 1 arc0)=true := by
  simp only [cells0,List.all_cons,List.all_nil,Bool.and_self,cell0_0_check]
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells0.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 1 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(1:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

end ArithmeticTopology.BinarySeparatorArc8
