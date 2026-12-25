import ArithmeticTopology.HeightTwoEntryData00
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite00
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨17267867552141610,17750014572998261,10000000000000000,[2,1,-1,-2]⟩,
⟨355000291459965220,355964570928680251,200000000000000000,[2,1,-1,-2,0]⟩,
⟨355964570928680251,358214556355681990,200000000000000000,[2,1,-1,-1,-2,-2]⟩,
⟨71642911271136398,72607190739851429,40000000000000000,[2,1,-1,-1,-2]⟩,
⟨1815179768496285725,1819197599615931688,1000000000000000000,[2,1,-1,-1,-2,0,-2]⟩,
⟨1819197599615931688,1820322592329432557,1000000000000000000,[2,1,-1,-1,-2,0,-2,0,-2]⟩,
⟨1820322592329432557,1821206515175755153,1000000000000000000,[2,1,-1,-1,-1,-2,-2,-2]⟩]
def allowed : List (List ℤ) := [[-2],[-2,0],[-1,-2,-2],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2],[-1,-1,-2,-2,-2]]
def leftEndpoint : ℚ := (1726786755214161/1000000000000000:ℚ)
def rightEndpoint : ℚ := (1821206515175755153/1000000000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨17267867552141610,17750014572998261,10000000000000000,[2,1,-1,-2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨1820322592329432557,1821206515175755153,1000000000000000000,[2,1,-1,-1,-1,-2,-2,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData00.cells_check
  simp only [HeightTwoEntryData00.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,⟨h.2.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 0 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 0)
    (hq : HeightTwoPhaseScale.phase r x 0≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 0++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 0)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 0 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*0) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*0+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 0 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite00
#print axioms ArithmeticTopology.HeightTwoLiteralFinite00.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite00.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite00.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite00.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite00.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite00.assigned_entry
