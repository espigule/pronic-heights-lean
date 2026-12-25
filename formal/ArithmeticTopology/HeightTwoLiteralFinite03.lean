import ArithmeticTopology.HeightTwoEntryData03
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite03
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨1838819765267613065,1838825772409815403,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩,
⟨1838825772409815403,1838831776527382863,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩,
⟨1838831776527382863,1838919836918372277,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2]⟩,
⟨1838919836918372277,1839053261753204721,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2]⟩,
⟨1839053261753204721,1839103296066266888,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,0]⟩,
⟨919551648033133444,919595678228628151,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2]⟩,
⟨1839191356457256302,1839207367437436195,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2]⟩,
⟨1839207367437436195,1839211703744569917,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
def allowed : List (List ℤ) := [[-2,-2,0,2,2],[-2,-2,0,2,2,2],[-2,-2],[-2],[-2,0],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2]]
def leftEndpoint : ℚ := (367763953053522613/200000000000000000:ℚ)
def rightEndpoint : ℚ := (1839211703744569917/1000000000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨1838819765267613065,1838825772409815403,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨1839207367437436195,1839211703744569917,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData03.cells_check
  simp only [HeightTwoEntryData03.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,⟨h.2.2.2.2.2.1,⟨h.2.2.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 3 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 3)
    (hq : HeightTwoPhaseScale.phase r x 3≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 3++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 3)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 3 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*3) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*3+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 3 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite03
#print axioms ArithmeticTopology.HeightTwoLiteralFinite03.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite03.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite03.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite03.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite03.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite03.assigned_entry
