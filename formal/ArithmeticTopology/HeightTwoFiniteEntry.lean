import ArithmeticTopology.HeightTwoEntryData00
import ArithmeticTopology.HeightTwoEntryData01
import ArithmeticTopology.HeightTwoEntryData02
import ArithmeticTopology.HeightTwoEntryData03
import ArithmeticTopology.HeightTwoEntryData04
import ArithmeticTopology.HeightTwoEntryData05
import ArithmeticTopology.HeightTwoEntryData06
import ArithmeticTopology.HeightTwoEntryData07
import ArithmeticTopology.HeightTwoEntryData08
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoFiniteEntry
open IntegerTraceChecker HeightTwoEntryChecker
def cells : List Cell := HeightTwoEntryData00.cells ++ HeightTwoEntryData01.cells ++ HeightTwoEntryData02.cells ++ HeightTwoEntryData03.cells ++ HeightTwoEntryData04.cells ++ HeightTwoEntryData05.cells ++ HeightTwoEntryData06.cells ++ HeightTwoEntryData07.cells ++ HeightTwoEntryData08.cells
def leftEndpoint : ℚ := 1726786755214161/1000000000000000
def rightEndpoint : ℚ := 36785734943349337/20000000000000000
theorem interval_chain : BernsteinCertificate.intervalChainCheck leftEndpoint rightEndpoint (cells.map (fun c => (left c,right c)))=true := by decide +kernel
theorem cells_check : cells.all HeightTwoEntryChecker.check=true := by
  simp only [cells,List.all_append,HeightTwoEntryData00.cells_check,HeightTwoEntryData01.cells_check,HeightTwoEntryData02.cells_check,HeightTwoEntryData03.cells_check,HeightTwoEntryData04.cells_check,HeightTwoEntryData05.cells_check,HeightTwoEntryData06.cells_check,HeightTwoEntryData07.cells_check,HeightTwoEntryData08.cells_check,Bool.and_self]
theorem finite_entry {x : ℝ} (hl : (leftEndpoint:ℝ)≤x) (hr : x≤(rightEndpoint:ℝ)) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧ HeightTwoDiamond.diamond (CentralWords.run x (1,1) ds) := by
  exact checked_cover leftEndpoint rightEndpoint (by norm_num [leftEndpoint,rightEndpoint]) cells interval_chain cells_check hl hr
end ArithmeticTopology.HeightTwoFiniteEntry
#print axioms ArithmeticTopology.HeightTwoFiniteEntry.interval_chain
#print axioms ArithmeticTopology.HeightTwoFiniteEntry.cells_check
#print axioms ArithmeticTopology.HeightTwoFiniteEntry.finite_entry
