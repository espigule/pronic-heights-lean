import ArithmeticTopology.HeightTwoEntryData02
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite02
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨918190510585540895,918202973060838879,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩,
⟨918202973060838879,918481091517894226,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2,-2]⟩,
⟨1836962183035788452,1837833897602678345,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2]⟩,
⟨367566779520535669,367627384438043252,200000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2,0]⟩,
⟨1838136922190216260,1838689008082579859,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-2]⟩,
⟨1838689008082579859,1838792783626257227,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-2,0,-2]⟩,
⟨1838792783626257227,1838819765267614068,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
def allowed : List (List ℤ) := [[-2,-2,0,2,2,2],[-2,-2],[-2],[-2,0],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2]]
def leftEndpoint : ℚ := (183638102117108179/100000000000000000:ℚ)
def rightEndpoint : ℚ := (459704941316903517/250000000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨918190510585540895,918202973060838879,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨1838792783626257227,1838819765267614068,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData02.cells_check
  simp only [HeightTwoEntryData02.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,⟨h.2.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 2 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 2)
    (hq : HeightTwoPhaseScale.phase r x 2≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 2++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 2)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 2 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*2) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*2+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 2 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite02
#print axioms ArithmeticTopology.HeightTwoLiteralFinite02.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite02.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite02.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite02.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite02.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite02.assigned_entry
