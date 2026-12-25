import ArithmeticTopology.BandEntryChunk00
import ArithmeticTopology.BandEntryChunk01
import ArithmeticTopology.BandEntryChunk02
import ArithmeticTopology.BandEntryChunk03
import ArithmeticTopology.BandEntryChunk04
import ArithmeticTopology.BandEntryChunk05
import ArithmeticTopology.BandEntryChunk06
import ArithmeticTopology.BandEntryChunk07

namespace ArithmeticTopology.BandEntryData
open CompactEntryChecker CentralWords TerminalRenewal
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def cells : List Cell := cells00 ++ cells01 ++ cells02 ++ cells03 ++ cells04 ++ cells05 ++ cells06 ++ cells07
theorem cells_accepted : cells.all cellCheck = true := by
  simp only [cells,List.all_append,cells00_accepted,cells01_accepted,cells02_accepted,cells03_accepted,cells04_accepted,cells05_accepted,cells06_accepted,cells07_accepted,Bool.and_self]
theorem cells_shape : cells.length = 367 ∧ ∀ c ∈ cells, c.word.length ≤ 16 := by decide +kernel
theorem cells_cover : BernsteinCertificate.intervalChainCheck (137/50) (2999/1000) (cells.map (fun c => (c.a,c.b))) = true := by decide +kernel
/-- The concrete compact certificate proves actual strict word entry at every
real parameter in the whole closed interval. The checker reconstructs every
state polynomial and the exact rational partition is kernel-checked. -/
theorem compact_entry {x : ℝ} (hl : (137:ℝ)/50 ≤ x)
    (hr : x ≤ 2999/1000) :
    ∃ ds : List ℤ, Admissible ds ∧ |(run x (1,1) ds).1| < 3/(x-1) ∧
      |(run x (1,1) ds).2| < radiusV x := by
  apply checked_partition_entry (137/50) (2999/1000)
    (by norm_num) cells cells_cover cells_accepted
  · norm_num
    exact hl
  · norm_num
    exact hr

end ArithmeticTopology.BandEntryData
#print axioms ArithmeticTopology.BandEntryData.cells_accepted
#print axioms ArithmeticTopology.BandEntryData.cells_cover
#print axioms ArithmeticTopology.BandEntryData.compact_entry

#print axioms ArithmeticTopology.BandEntryData.cells_shape
