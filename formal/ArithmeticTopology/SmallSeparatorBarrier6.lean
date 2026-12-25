import ArithmeticTopology.DeepEscapeChecker

namespace ArithmeticTopology.SmallSeparatorBarrier6
open BoundedEscapeChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def arc0 : Arc := ⟨71/25,613/200,0,1/2⟩
def cell0_0 : DeepEscapeChecker.Cell := ⟨0,1,5,(.branch (5) 1 ![(.branch (-5) 4 ![(.branch (-2) 5 ![(.branch (-2) 4 ![(.leaf 0),(.branch (-5) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3)]),(.branch (-5) 1 ![(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-5) 2 ![(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3)])])⟩
theorem cell0_0_check : DeepEscapeChecker.cellCheck 5 arc0 cell0_0=true := by decide +kernel
def cells0 : List DeepEscapeChecker.Cell := [cell0_0]
theorem arc0_checks : cells0.all (DeepEscapeChecker.cellCheck 5 arc0)=true := by
  simp only [cells0,List.all_cons,List.all_nil,Bool.and_self,cell0_0_check]
theorem arc0_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells0.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc0_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc0 t) (hT : c.im^2=arcT arc0 t) : c∉coreClosure 5 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(5:ℕ)) arc0 cells0 arc0_chain arc0_checks ht0 ht1 hx hT

def arc1 : Arc := ⟨613/200,16/5,1/2,1/2⟩
def cell1_0 : DeepEscapeChecker.Cell := ⟨0,1,5,(.branch (5) 1 ![(.branch (-4) 4 ![(.branch (-5) 6 ![(.branch (-5) 10 ![(.branch (-5) 11 ![(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.branch (-5) 6 ![(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 1)]),(.branch (-5) 3 ![(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3),(.leaf 3)]),(.leaf 3),(.leaf 3),(.leaf 3)])])⟩
theorem cell1_0_check : DeepEscapeChecker.cellCheck 5 arc1 cell1_0=true := by decide +kernel
def cells1 : List DeepEscapeChecker.Cell := [cell1_0]
theorem arc1_checks : cells1.all (DeepEscapeChecker.cellCheck 5 arc1)=true := by
  simp only [cells1,List.all_cons,List.all_nil,Bool.and_self,cell1_0_check]
theorem arc1_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells1.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc1_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc1 t) (hT : c.im^2=arcT arc1 t) : c∉coreClosure 5 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(5:ℕ)) arc1 cells1 arc1_chain arc1_checks ht0 ht1 hx hT

def arc2 : Arc := ⟨16/5,16/5,1/2,0⟩
def cell2_0 : DeepEscapeChecker.Cell := ⟨0,1,0,(.leaf 2)⟩
theorem cell2_0_check : DeepEscapeChecker.cellCheck 5 arc2 cell2_0=true := by decide +kernel
def cells2 : List DeepEscapeChecker.Cell := [cell2_0]
theorem arc2_checks : cells2.all (DeepEscapeChecker.cellCheck 5 arc2)=true := by
  simp only [cells2,List.all_cons,List.all_nil,Bool.and_self,cell2_0_check]
theorem arc2_chain : BernsteinCertificate.intervalChainCheck 0 1 (cells2.map (fun c => (c.left,c.right)))=true := by decide +kernel
theorem arc2_excluded {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1) {c : ℂ}
    (hx : c.re=arcX arc2 t) (hT : c.im^2=arcT arc2 t) : c∉coreClosure 5 :=
  DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(5:ℕ)) arc2 cells2 arc2_chain arc2_checks ht0 ht1 hx hT

end ArithmeticTopology.SmallSeparatorBarrier6
