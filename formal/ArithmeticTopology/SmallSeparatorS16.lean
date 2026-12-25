import ArithmeticTopology.DeepEscapeChecker

namespace ArithmeticTopology.SmallSeparatorS16
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨111/25,1821/400,0,9/20⟩
def cell0_0 : DeepEscapeChecker.Cell := ⟨0,1/8,3,(.branch (8) 3 ![(.branch (-13) 3 ![(.branch (-8) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_0_check : DeepEscapeChecker.cellCheck 15 arc0 cell0_0=true := by decide +kernel
def cell0_1 : DeepEscapeChecker.Cell := ⟨1/8,3/16,3,(.branch (8) 3 ![(.branch (-13) 3 ![(.branch (-8) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_1_check : DeepEscapeChecker.cellCheck 15 arc0 cell0_1=true := by decide +kernel
def cell0_2 : DeepEscapeChecker.Cell := ⟨3/16,13/64,3,(.branch (8) 3 ![(.branch (-13) 3 ![(.branch (-8) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_2_check : DeepEscapeChecker.cellCheck 15 arc0 cell0_2=true := by decide +kernel
def cell0_3 : DeepEscapeChecker.Cell := ⟨13/64,7/32,3,(.branch (8) 3 ![(.branch (-12) 2 ![(.branch (-15) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_3_check : DeepEscapeChecker.cellCheck 15 arc0 cell0_3=true := by decide +kernel
def cell0_4 : DeepEscapeChecker.Cell := ⟨7/32,1/4,3,(.branch (8) 3 ![(.branch (-12) 2 ![(.branch (-15) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_4_check : DeepEscapeChecker.cellCheck 15 arc0 cell0_4=true := by decide +kernel
def cell0_5 : DeepEscapeChecker.Cell := ⟨1/4,1/2,3,(.branch (8) 3 ![(.branch (-12) 2 ![(.branch (-15) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_5_check : DeepEscapeChecker.cellCheck 15 arc0 cell0_5=true := by decide +kernel
def cell0_6 : DeepEscapeChecker.Cell := ⟨1/2,1,3,(.branch (8) 3 ![(.branch (-12) 3 ![(.branch (-15) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_6_check : DeepEscapeChecker.cellCheck 15 arc0 cell0_6=true := by decide +kernel
def cells0 : List DeepEscapeChecker.Cell := [cell0_0,cell0_1,cell0_2,cell0_3,cell0_4,cell0_5,cell0_6]
theorem arc0_checks : cells0.all (DeepEscapeChecker.cellCheck 15 arc0)=true := by
  simp only [cells0,List.all_cons,List.all_nil,Bool.and_self,cell0_0_check,cell0_1_check,cell0_2_check,cell0_3_check,cell0_4_check,cell0_5_check,cell0_6_check]
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells0.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 15 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(15:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨1821/400,47/10,9/20,9/20⟩
def cell1_0 : DeepEscapeChecker.Cell := ⟨0,1/4,4,(.branch (8) 3 ![(.branch (-12) 3 ![(.branch (-15) 3 ![(.branch (-15) 4 ![(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell1_0_check : DeepEscapeChecker.cellCheck 15 arc1 cell1_0=true := by decide +kernel
def cell1_1 : DeepEscapeChecker.Cell := ⟨1/4,1/2,1,(.branch (9) 2 ![(.leaf 3),(.leaf 3)])⟩
theorem cell1_1_check : DeepEscapeChecker.cellCheck 15 arc1 cell1_1=true := by decide +kernel
def cell1_2 : DeepEscapeChecker.Cell := ⟨1/2,1,1,(.branch (9) 2 ![(.leaf 3),(.leaf 3)])⟩
theorem cell1_2_check : DeepEscapeChecker.cellCheck 15 arc1 cell1_2=true := by decide +kernel
def cells1 : List DeepEscapeChecker.Cell := [cell1_0,cell1_1,cell1_2]
theorem arc1_checks : cells1.all (DeepEscapeChecker.cellCheck 15 arc1)=true := by
  simp only [cells1,List.all_cons,List.all_nil,Bool.and_self,cell1_0_check,cell1_1_check,cell1_2_check]
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells1.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 15 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(15:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨47/10,47/10,9/20,0⟩
def cell2_0 : DeepEscapeChecker.Cell := ⟨0,1,1,(.branch (9) 2 ![(.leaf 3),(.leaf 3)])⟩
theorem cell2_0_check : DeepEscapeChecker.cellCheck 15 arc2 cell2_0=true := by decide +kernel
def cells2 : List DeepEscapeChecker.Cell := [cell2_0]
theorem arc2_checks : cells2.all (DeepEscapeChecker.cellCheck 15 arc2)=true := by
  simp only [cells2,List.all_cons,List.all_nil,Bool.and_self,cell2_0_check]
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells2.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 15 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(15:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.SmallSeparatorS16
