import ArithmeticTopology.BoundedEscapeChecker

namespace ArithmeticTopology.BoundedSeparatorB01
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨1364663/250000,688019/125000,0,7/10⟩
def cells0 : List Cell := [
  ⟨0,1/2,(.branch (10) 3 ![(.branch (-20) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/2,5/8,(.branch (10) 3 ![(.branch (-21) 3 ![(.leaf 0),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨5/8,3/4,(.branch (10) 3 ![(.branch (-21) 3 ![(.branch (-18) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨3/4,7/8,(.branch (10) 3 ![(.branch (-21) 3 ![(.branch (-19) 3 ![(.branch (-23) 3 ![(.branch (-23) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨7/8,15/16,(.branch (10) 3 ![(.branch (-21) 3 ![(.branch (-19) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨15/16,61/64,(.branch (10) 3 ![(.branch (-21) 3 ![(.branch (-19) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨61/64,31/32,(.branch (10) 3 ![(.branch (-21) 3 ![(.branch (-20) 3 ![(.branch (-23) 3 ![(.branch (-23) 3 ![(.branch (-23) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨31/32,1,(.branch (10) 3 ![(.branch (-21) 3 ![(.branch (-20) 3 ![(.branch (-23) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc0_checks : (cells0).all (cellCheck 23 arc0)=true := by decide +kernel
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells0).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 23 :=
  checked_arc_not_mem_core (by norm_num : 1≤(23:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨688019/125000,119/20,7/10,7/10⟩
def cells1 : List Cell := [
  ⟨0,1/32,(.branch (10) 3 ![(.branch (-21) 3 ![(.branch (-20) 4 ![(.branch (-23) 6 ![(.branch (-23) 10 ![(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/32,1/16,(.branch (10) 3 ![(.branch (-20) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/16,1/8,(.branch (10) 3 ![(.branch (-20) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/8,1/4,(.branch (11) 2 ![(.leaf 3),(.leaf 3)])⟩,
  ⟨1/4,1/2,(.branch (11) 2 ![(.leaf 3),(.leaf 3)])⟩,
  ⟨1/2,1,(.branch (11) 2 ![(.leaf 3),(.leaf 3)])⟩
]
theorem arc1_checks : (cells1).all (cellCheck 23 arc1)=true := by decide +kernel
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells1).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 23 :=
  checked_arc_not_mem_core (by norm_num : 1≤(23:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨119/20,119/20,7/10,0⟩
def cells2 : List Cell := [
  ⟨0,1,(.leaf 0)⟩
]
theorem arc2_checks : (cells2).all (cellCheck 23 arc2)=true := by decide +kernel
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells2).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 23 :=
  checked_arc_not_mem_core (by norm_num : 1≤(23:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.BoundedSeparatorB01
