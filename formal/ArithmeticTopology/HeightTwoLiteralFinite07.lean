import ArithmeticTopology.HeightTwoEntryData07
import ArithmeticTopology.HeightTwoLiteralFiniteBase
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLiteralFinite07
open IntegerTraceChecker HeightTwoLiteralFinite

def cells : List Cell := [⟨459821610918460243,459821612186141475,250000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩,
⟨367857289748913180,367857290547153731,200000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩,
⟨1839286452735768655,1839286509562536076,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2]⟩,
⟨919643254781268038,919643298958785039,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2]⟩,
⟨1839286597917570078,1839286633101555227,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,0]⟩,
⟨1839286633101555227,1839286691412472279,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2]⟩,
⟨1839286691412472279,1839286702213403618,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2]⟩,
⟨919643351106701809,919643352572756165,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
def allowed : List (List ℤ) := [[-2,-2,0,2,2],[-2,-2,0,2,2,2],[-2,-2],[-2],[-2,0],[-1,-2],[-1,-2,0,-2],[-1,-2,0,-2,0,-2]]
def leftEndpoint : ℚ := (459821610918460243/250000000000000000:ℚ)
def rightEndpoint : ℚ := (183928670514551233/100000000000000000:ℚ)

theorem first_checked : HeightTwoStrictEntryChecker.check ⟨459821610918460243,459821612186141475,250000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2]⟩=true := by decide +kernel
theorem last_checked : HeightTwoStrictEntryChecker.check ⟨919643351106701809,919643352572756165,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩=true := by decide +kernel
theorem cells_checked : cells.all HeightTwoStrictEntryChecker.check=true := by
  have h := HeightTwoEntryData07.cells_check
  simp only [HeightTwoEntryData07.cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true] at h
  simp only [cells,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨first_checked,⟨h.2.1,⟨h.2.2.1,⟨h.2.2.2.1,⟨h.2.2.2.2.1,⟨h.2.2.2.2.2.1,⟨h.2.2.2.2.2.2.1,last_checked⟩⟩⟩⟩⟩⟩⟩
theorem chain_checked : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint
    (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem shape_checked : shapeCheck 7 allowed cells=true := by decide +kernel

noncomputable section
theorem assigned_entry {r x : ℝ} (hl : ((1839286755214161/1000000000000000:ℚ):ℝ)≤r) (hu : r≤((919643377607081/500000000000000:ℚ):ℝ))
    (hp : (9:ℝ)/80≤HeightTwoPhaseScale.phase r x 7)
    (hq : HeightTwoPhaseScale.phase r x 7≤(9/80)*r^3) :
    ∃ds∈allowed, HeightTwoDiamond.Admissible (HeightTwoPhaseDynamics.entryWord 7++ds) ∧
      HeightTwoDiamondTransfer.diamondSize (CentralWords.run x
        (CentralWords.run x (1,1) (HeightTwoPhaseDynamics.entryWord 7)) ds)<1 := by
  have hb := phase_interval (L:=((1839286755214161/1000000000000000:ℚ):ℝ)) (U:=((919643377607081/500000000000000:ℚ):ℝ)) (by norm_num) hl hu 7 hp hq
  have hL : (leftEndpoint:ℝ)≤((1839286755214161/1000000000000000:ℚ):ℝ)-(9/80)/((1839286755214161/1000000000000000:ℚ):ℝ)^(3*7) := by norm_num [leftEndpoint]
  have hU : ((919643377607081/500000000000000:ℚ):ℝ)-(9/80)/((919643377607081/500000000000000:ℚ):ℝ)^(3*7+3)≤(rightEndpoint:ℝ) := by norm_num [rightEndpoint]
  exact checked_assigned_entry 7 allowed cells leftEndpoint rightEndpoint
    (by norm_num [leftEndpoint,rightEndpoint]) chain_checked cells_checked shape_checked
    (hL.trans hb.1) (hb.2.trans hU)
end
end ArithmeticTopology.HeightTwoLiteralFinite07
#print axioms ArithmeticTopology.HeightTwoLiteralFinite07.first_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite07.last_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite07.cells_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite07.chain_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite07.shape_checked
#print axioms ArithmeticTopology.HeightTwoLiteralFinite07.assigned_entry
