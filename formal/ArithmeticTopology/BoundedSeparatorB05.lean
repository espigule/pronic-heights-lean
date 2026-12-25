import ArithmeticTopology.BoundedEscapeChecker

namespace ArithmeticTopology.BoundedSeparatorB05
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨7455663/1000000,7539663/1000000,0,7/10⟩
def cells0 : List Cell := [
  ⟨0,1/4,(.branch (14) 3 ![(.branch (-43) 3 ![(.branch (-36) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/4,1/2,(.branch (14) 3 ![(.branch (-42) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/2,1,(.branch (14) 3 ![(.branch (-42) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc0_checks : (cells0).all (cellCheck 49 arc0)=true := by decide +kernel
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells0).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 49 :=
  checked_arc_not_mem_core (by norm_num : 1≤(49:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨7539663/1000000,159/20,7/10,7/10⟩
def cells1 : List Cell := [
  ⟨0,1/16,(.branch (14) 3 ![(.branch (-42) 3 ![(.branch (-49) 3 ![(.branch (-49) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/16,1/8,(.branch (14) 3 ![(.branch (-41) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/8,1/4,(.branch (15) 2 ![(.leaf 3),(.leaf 3)])⟩,
  ⟨1/4,1/2,(.branch (15) 2 ![(.leaf 3),(.leaf 3)])⟩,
  ⟨1/2,1,(.branch (15) 2 ![(.branch (-49) 1 ![(.leaf 3)]),(.leaf 3)])⟩
]
theorem arc1_checks : (cells1).all (cellCheck 49 arc1)=true := by decide +kernel
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells1).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 49 :=
  checked_arc_not_mem_core (by norm_num : 1≤(49:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨159/20,159/20,7/10,0⟩
def cells2 : List Cell := [
  ⟨0,1,(.branch (15) 2 ![(.branch (-49) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3)])⟩
]
theorem arc2_checks : (cells2).all (cellCheck 49 arc2)=true := by decide +kernel
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells2).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 49 :=
  checked_arc_not_mem_core (by norm_num : 1≤(49:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.BoundedSeparatorB05
