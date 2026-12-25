import ArithmeticTopology.HeightTwoEntryData05
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite05
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨1839274693448953153,1839274889773801988,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩,
⟨1839274889773801988,1839275044301060851,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩,
⟨1839275044301060851,1839277244431099839,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2]⟩,
⟨1839277244431099839,1839280665233170898,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2]⟩,
⟨1839280665233170898,1839282027437283245,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,0]⟩,
⟨367856405487456649,367856857007134914,200000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2]⟩,
⟨1839284285035674570,1839284703206887237,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2]⟩,
⟨1839284703206887237,1839284816728738206,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
def allowed : List (List ℤ) := [[-2,-2,0,2,2],[-2,-2,0,2,2,2],[-2,-2],[-2],[-2,0],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2]]
def leftEndpoint : ℚ := (1839274693448953153/1000000000000000000:ℚ)
def rightEndpoint : ℚ := (919642408364369103/500000000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨1839274693448953153,1839274889773801988,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨1839284703206887237,1839284816728738206,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData05.cells_check
  simp only [HeightTwoEntryData05.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,⟨h.2.2.2.2.2.1,⟨h.2.2.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 5 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 5)
    (hq : HeightTwoPhaseScale.phase r x 5≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 5++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 5)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 5 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*5) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*5+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 5 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite05
#print axioms ArithmeticTopology.HeightTwoLiteralFinite05.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite05.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite05.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite05.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite05.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite05.assigned_entry
