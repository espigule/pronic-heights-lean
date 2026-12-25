import ArithmeticTopology.HeightTwoEntryData06
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite06
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨919642408364362179,919642424140334508,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩,
⟨459821212070167254,459821218278812415,250000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩,
⟨459821218278812415,459821306676335441,250000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2]⟩,
⟨1839285226705341764,1839285776473541455,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2]⟩,
⟨1839285776473541455,1839285995397769711,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,0]⟩,
⟨1839285995397769711,1839286358223732917,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2]⟩,
⟨1839286358223732917,1839286425429411850,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2]⟩,
⟨919643212714705925,919643221836939786,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
def allowed : List (List ℤ) := [[-2,-2,0,2,2],[-2,-2,0,2,2,2],[-2,-2],[-2],[-2,0],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2]]
def leftEndpoint : ℚ := (919642408364362179/500000000000000000:ℚ)
def rightEndpoint : ℚ := (459821610918469893/250000000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨919642408364362179,919642424140334508,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨919643212714705925,919643221836939786,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData06.cells_check
  simp only [HeightTwoEntryData06.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,⟨h.2.2.2.2.2.1,⟨h.2.2.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 6 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 6)
    (hq : HeightTwoPhaseScale.phase r x 6≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 6++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 6)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 6 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*6) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*6+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 6 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite06
#print axioms ArithmeticTopology.HeightTwoLiteralFinite06.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite06.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite06.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite06.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite06.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite06.assigned_entry
