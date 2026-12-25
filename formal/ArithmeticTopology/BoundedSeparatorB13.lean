import ArithmeticTopology.BoundedEscapeChecker

namespace ArithmeticTopology.BoundedSeparatorB13
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨7961814209/548800000,568711303/39200000,0,3513/1400000⟩
def cells0 : List Cell := [
  ⟨0,1,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-186) 3 ![(.branch (-180) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc0_checks : (cells0).all (cellCheck 196 arc0)=true := by decide +kernel
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells0).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 196 :=
  checked_arc_not_mem_core (by norm_num : 1≤(196:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨568711303/39200000,3981028543/274400000,3513/1400000,3513/1400000⟩
def cells1 : List Cell := [
  ⟨0,1/2,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-186) 3 ![(.branch (-180) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨1/2,3/4,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-186) 3 ![(.branch (-180) 3 ![(.branch (-196) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨3/4,49/64,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-186) 3 ![(.branch (-180) 3 ![(.branch (-196) 3 ![(.branch (-196) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨49/64,25/32,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-185) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨25/32,13/16,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-185) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨13/16,7/8,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-185) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩,
  ⟨7/8,1,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-185) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc1_checks : (cells1).all (cellCheck 196 arc1)=true := by decide +kernel
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells1).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 196 :=
  checked_arc_not_mem_core (by norm_num : 1≤(196:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨3981028543/274400000,7961913053/548800000,3513/1400000,0⟩
def cells2 : List Cell := [
  ⟨0,1,(.branch (28) 3 ![(.branch (-182) 3 ![(.branch (-186) 3 ![(.branch (-179) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
]
theorem arc2_checks : (cells2).all (cellCheck 196 arc2)=true := by decide +kernel
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 ((cells2).map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 196 :=
  checked_arc_not_mem_core (by norm_num : 1≤(196:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.BoundedSeparatorB13
