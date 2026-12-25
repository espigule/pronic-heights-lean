import ArithmeticTopology.BoundedEscapeChecker

namespace ArithmeticTopology.BoundedSeparatorB10
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨191503619/16637500,191507179/16637500,0,16/6875⟩
def cells0 : List Cell := [
  ⟨0,1/2,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-111) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/2,3/4,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-111) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨3/4,7/8,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-111) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨7/8,1,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-112) 3 ![(.branch (-109) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc0_checks : (cells0).all (cellCheck 121 arc0)=true := by decide +kernel
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells0).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 121 :=
  checked_arc_not_mem_core (by norm_num : 1≤(121:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨191507179/16637500,3064207051/266200000,16/6875,16/6875⟩
def cells1 : List Cell := [
  ⟨0,1/8,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-112) 3 ![(.branch (-109) 3 ![(.branch (-121) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/8,1/4,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-111) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/4,1/2,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-111) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/2,3/4,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-111) 3 ![(.branch (-121) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨3/4,7/8,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-113) 3 ![(.branch (-111) 3 ![(.branch (-121) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨7/8,1,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-112) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc1_checks : (cells1).all (cellCheck 121 arc1)=true := by decide +kernel
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells1).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 121 :=
  checked_arc_not_mem_core (by norm_num : 1≤(121:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨3064207051/266200000,3064150091/266200000,16/6875,0⟩
def cells2 : List Cell := [
  ⟨0,1,(.branch (22) 3 ![(.branch (-110) 3 ![(.branch (-112) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc2_checks : (cells2).all (cellCheck 121 arc2)=true := by decide +kernel
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells2).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 121 :=
  checked_arc_not_mem_core (by norm_num : 1≤(121:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.BoundedSeparatorB10
