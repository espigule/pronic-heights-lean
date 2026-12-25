import ArithmeticTopology.DeepEscapeChecker

namespace ArithmeticTopology.SmallSeparatorProper12
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨24809/6400,24959/6400,0,1/16⟩
def cell0_0 : DeepEscapeChecker.Cell := ⟨0,1/16,5,(.branch (7) 3 ![(.branch (-10) 3 ![(.branch (-6) 3 ![(.branch (-6) 3 ![(.branch (-5) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-11) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_0_check : DeepEscapeChecker.cellCheck 11 arc0 cell0_0=true := by decide +kernel
def cell0_1 : DeepEscapeChecker.Cell := ⟨1/16,1/8,5,(.branch (7) 3 ![(.branch (-10) 3 ![(.branch (-6) 3 ![(.branch (-5) 2 ![(.branch (-11) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_1_check : DeepEscapeChecker.cellCheck 11 arc0 cell0_1=true := by decide +kernel
def cell0_2 : DeepEscapeChecker.Cell := ⟨1/8,1/4,4,(.branch (7) 3 ![(.branch (-10) 3 ![(.branch (-6) 3 ![(.branch (-5) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_2_check : DeepEscapeChecker.cellCheck 11 arc0 cell0_2=true := by decide +kernel
def cell0_3 : DeepEscapeChecker.Cell := ⟨1/4,1/2,4,(.branch (7) 3 ![(.branch (-10) 3 ![(.branch (-6) 3 ![(.branch (-5) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_3_check : DeepEscapeChecker.cellCheck 11 arc0 cell0_3=true := by decide +kernel
def cell0_4 : DeepEscapeChecker.Cell := ⟨1/2,1,4,(.branch (7) 3 ![(.branch (-10) 3 ![(.branch (-6) 3 ![(.branch (-5) 2 ![(.leaf 3),(.leaf 3)]),(.branch (-11) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell0_4_check : DeepEscapeChecker.cellCheck 11 arc0 cell0_4=true := by decide +kernel
def cells0 : List DeepEscapeChecker.Cell := [cell0_0,cell0_1,cell0_2,cell0_3,cell0_4]
theorem arc0_checks : cells0.all (DeepEscapeChecker.cellCheck 11 arc0)=true := by
  simp only [cells0,List.all_cons,List.all_nil,Bool.and_self,cell0_0_check,cell0_1_check,cell0_2_check,cell0_3_check,cell0_4_check]
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells0.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 11 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(11:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨24959/6400,39/10,1/16,1/16⟩
def cell1_0 : DeepEscapeChecker.Cell := ⟨0,1,4,(.branch (7) 3 ![(.branch (-10) 3 ![(.branch (-5) 2 ![(.branch (-11) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell1_0_check : DeepEscapeChecker.cellCheck 11 arc1 cell1_0=true := by decide +kernel
def cells1 : List DeepEscapeChecker.Cell := [cell1_0]
theorem arc1_checks : cells1.all (DeepEscapeChecker.cellCheck 11 arc1)=true := by
  simp only [cells1,List.all_cons,List.all_nil,Bool.and_self,cell1_0_check]
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells1.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 11 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(11:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨39/10,1403/320,1/16,2⟩
def cell2_0 : DeepEscapeChecker.Cell := ⟨0,1/8,4,(.branch (7) 3 ![(.branch (-10) 3 ![(.branch (-5) 2 ![(.branch (-11) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell2_0_check : DeepEscapeChecker.cellCheck 11 arc2 cell2_0=true := by decide +kernel
def cell2_1 : DeepEscapeChecker.Cell := ⟨1/8,1/4,3,(.branch (7) 3 ![(.branch (-9) 2 ![(.branch (-11) 1 ![(.leaf 3)]),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell2_1_check : DeepEscapeChecker.cellCheck 11 arc2 cell2_1=true := by decide +kernel
def cell2_2 : DeepEscapeChecker.Cell := ⟨1/4,1/2,3,(.branch (7) 3 ![(.branch (-9) 3 ![(.branch (-11) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])⟩
theorem cell2_2_check : DeepEscapeChecker.cellCheck 11 arc2 cell2_2=true := by decide +kernel
def cell2_3 : DeepEscapeChecker.Cell := ⟨1/2,1,1,(.branch (8) 2 ![(.leaf 3),(.leaf 3)])⟩
theorem cell2_3_check : DeepEscapeChecker.cellCheck 11 arc2 cell2_3=true := by decide +kernel
def cells2 : List DeepEscapeChecker.Cell := [cell2_0,cell2_1,cell2_2,cell2_3]
theorem arc2_checks : cells2.all (DeepEscapeChecker.cellCheck 11 arc2)=true := by
  simp only [cells2,List.all_cons,List.all_nil,Bool.and_self,cell2_0_check,cell2_1_check,cell2_2_check,cell2_3_check]
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells2.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 11 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(11:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.SmallSeparatorProper12
