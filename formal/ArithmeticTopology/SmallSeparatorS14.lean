import ArithmeticTopology.DeepEscapeChecker

namespace ArithmeticTopology.SmallSeparatorS14
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨101/25,1661/400,0,1/4⟩
def cell0_0 : DeepEscapeChecker.Cell := ⟨0,1/2,4,(.branch (7) 3 ![(.branch (-9) 4 ![(.branch (-7) 6 ![(.branch (-13) 4 ![(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 1)]),(.branch (-13) 3 ![(.branch (-13) 3 ![(.leaf 3),(.leaf 3),(.leaf 1)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_0_check : DeepEscapeChecker.cellCheck 13 arc0 cell0_0=true := by decide +kernel
def cell0_1 : DeepEscapeChecker.Cell := ⟨1/2,1,4,(.branch (7) 3 ![(.branch (-9) 4 ![(.branch (-7) 6 ![(.branch (-13) 4 ![(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 1)]),(.branch (-13) 3 ![(.branch (-13) 3 ![(.leaf 3),(.leaf 3),(.leaf 1)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_1_check : DeepEscapeChecker.cellCheck 13 arc0 cell0_1=true := by decide +kernel
def cells0 : List DeepEscapeChecker.Cell := [cell0_0,cell0_1]
theorem arc0_checks : cells0.all (DeepEscapeChecker.cellCheck 13 arc0)=true := by
  simp only [cells0,List.all_cons,List.all_nil,Bool.and_self,cell0_0_check,cell0_1_check]
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells0.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 13 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(13:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨1661/400,17/4,1/4,1/4⟩
def cell1_0 : DeepEscapeChecker.Cell := ⟨0,1,2,(.branch (7) 3 ![(.branch (-7) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-13) 1 ![(.leaf 3)]),(.leaf 3)])⟩
theorem cell1_0_check : DeepEscapeChecker.cellCheck 13 arc1 cell1_0=true := by decide +kernel
def cells1 : List DeepEscapeChecker.Cell := [cell1_0]
theorem arc1_checks : cells1.all (DeepEscapeChecker.cellCheck 13 arc1)=true := by
  simp only [cells1,List.all_cons,List.all_nil,Bool.and_self,cell1_0_check]
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells1.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 13 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(13:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨17/4,17/4,1/4,0⟩
def cell2_0 : DeepEscapeChecker.Cell := ⟨0,1,2,(.branch (8) 2 ![(.branch (-13) 1 ![(.leaf 3)]),(.leaf 3)])⟩
theorem cell2_0_check : DeepEscapeChecker.cellCheck 13 arc2 cell2_0=true := by decide +kernel
def cells2 : List DeepEscapeChecker.Cell := [cell2_0]
theorem arc2_checks : cells2.all (DeepEscapeChecker.cellCheck 13 arc2)=true := by
  simp only [cells2,List.all_cons,List.all_nil,Bool.and_self,cell2_0_check]
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells2.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 13 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(13:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.SmallSeparatorS14
