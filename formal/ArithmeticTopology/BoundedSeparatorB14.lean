import ArithmeticTopology.BoundedEscapeChecker

namespace ArithmeticTopology.BoundedSeparatorB14
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨669853/43200,16747033/1080000,0,1/150⟩
def cells0 : List Cell := [
  ⟨0,1,(.branch (30) 3 ![(.branch (-210) 3 ![(.branch (-215) 3 ![(.branch (-196) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc0_checks : (cells0).all (cellCheck 225 arc0)=true := by decide +kernel
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells0).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 225 :=
  checked_arc_not_mem_core (by norm_num : 1≤(225:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨16747033/1080000,1116887/72000,1/150,1/10⟩
def cells1 : List Cell := [
  ⟨0,1,(.branch (30) 3 ![(.branch (-210) 3 ![(.branch (-214) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc1_checks : (cells1).all (cellCheck 225 arc1)=true := by decide +kernel
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells1).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 225 :=
  checked_arc_not_mem_core (by norm_num : 1≤(225:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨1116887/72000,1117199/72000,1/10,1/10⟩
def cells2 : List Cell := [
  ⟨0,1,(.branch (30) 3 ![(.branch (-210) 3 ![(.branch (-214) 4 ![(.branch (-225) 11 ![(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc2_checks : (cells2).all (cellCheck 225 arc2)=true := by decide +kernel
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells2).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 225 :=
  checked_arc_not_mem_core (by norm_num : 1≤(225:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

def arc3 : Arc := ⟨1117199/72000,1116959/72000,1/10,0⟩
def cells3 : List Cell := [
  ⟨0,1,(.branch (30) 3 ![(.branch (-209) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc3_checks : (cells3).all (cellCheck 225 arc3)=true := by decide +kernel
theorem arc3_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells3).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc3_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc3 t) (hT : c.im^2=arcT arc3 t) : c∉coreClosure 225 :=
  checked_arc_not_mem_core (by norm_num : 1≤(225:ℕ)) arc3 cells3 arc3_chain arc3_checks ht0 ht1 hx hT

end ArithmeticTopology.BoundedSeparatorB14
