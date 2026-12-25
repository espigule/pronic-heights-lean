import ArithmeticTopology.HeightTwoEntryData01
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite01
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨1821206515175754123,1824047794454901721,1000000000000000000,[2,1,-1,-1,-1,-2,-2,-2]⟩,
⟨1824047794454901721,1829988406276308076,1000000000000000000,[2,1,-1,-1,-1,-2,-2]⟩,
⟨914994203138154038,915929203781349299,500000000000000000,[2,1,-1,-1,-1,-2,-2,0]⟩,
⟨1831858407562698598,1835541586891970537,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-2]⟩,
⟨1835541586891970537,1836187305568210359,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-2,0,-2]⟩,
⟨1836187305568210359,1836381021171082800,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
def allowed : List (List ℤ) := [[-2,-2],[-2],[-2,0],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2]]
def leftEndpoint : ℚ := (1821206515175754123/1000000000000000000:ℚ)
def rightEndpoint : ℚ := (4590952552927707/2500000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨1821206515175754123,1824047794454901721,1000000000000000000,[2,1,-1,-1,-1,-2,-2,-2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨1836187305568210359,1836381021171082800,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-2,0,-2,0,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData01.cells_check
  simp only [HeightTwoEntryData01.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 1 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 1)
    (hq : HeightTwoPhaseScale.phase r x 1≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 1++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 1)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 1 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*1) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*1+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 1 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite01
#print axioms ArithmeticTopology.HeightTwoLiteralFinite01.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite01.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite01.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite01.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite01.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite01.assigned_entry
