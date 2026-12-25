import ArithmeticTopology.HeightTwoEntryData04
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite04
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨919605851872284125,919606462664755868,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩,
⟨1839212925329511736,1839213886838623311,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩,
⟨1839213886838623311,1839227576625203129,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2]⟩,
⟨1839227576625203129,1839248861753736094,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2]⟩,
⟨1839248861753736094,1839257337745366387,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,0]⟩,
⟨1839257337745366387,1839271385115206682,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2]⟩,
⟨919635692557603341,919636993543116012,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2]⟩,
⟨1839273987086232024,1839274693448957911,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
def allowed : List (List ℤ) := [[-2,-2,0,2,2],[-2,-2,0,2,2,2],[-2,-2],[-2],[-2,0],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2]]
def leftEndpoint : ℚ := (7356846814978273/4000000000000000:ℚ)
def rightEndpoint : ℚ := (1839274693448957911/1000000000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨919605851872284125,919606462664755868,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨1839273987086232024,1839274693448957911,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData04.cells_check
  simp only [HeightTwoEntryData04.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,⟨h.2.2.2.2.2.1,⟨h.2.2.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 4 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 4)
    (hq : HeightTwoPhaseScale.phase r x 4≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 4++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 4)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 4 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*4) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*4+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 4 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite04
#print axioms ArithmeticTopology.HeightTwoLiteralFinite04.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite04.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite04.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite04.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite04.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite04.assigned_entry
