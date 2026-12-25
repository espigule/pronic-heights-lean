import ArithmeticTopology.CompactEntryChunk00
import ArithmeticTopology.CompactEntryChunk01
import ArithmeticTopology.CompactEntryChunk02
import ArithmeticTopology.CompactEntryChunk03
import ArithmeticTopology.CompactEntryChunk04
import ArithmeticTopology.CompactEntryChunk05
import ArithmeticTopology.CompactEntryChunk06
import ArithmeticTopology.CompactEntryChunk07
import ArithmeticTopology.CompactEntryChunk08
import ArithmeticTopology.CompactEntryChunk09
import ArithmeticTopology.CompactEntryChunk10
import ArithmeticTopology.CompactEntryChunk11

namespace ArithmeticTopology.CompactEntryData
open CompactEntryChecker CentralWords TerminalRenewal
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def cells : List Cell := cells00 ++ cells01 ++ cells02 ++ cells03 ++ cells04 ++ cells05 ++ cells06 ++ cells07 ++ cells08 ++ cells09 ++ cells10 ++ cells11
theorem cells_accepted : cells.all cellCheck = true := by
  simp only [cells,List.all_append,cells00_accepted,cells01_accepted,cells02_accepted,cells03_accepted,cells04_accepted,cells05_accepted,cells06_accepted,cells07_accepted,cells08_accepted,cells09_accepted,cells10_accepted,cells11_accepted,Bool.and_self]
theorem cells_shape : cells.length = 567 ∧ ∀ c ∈ cells, c.word.length ≤ 38 := by decide +kernel
theorem cells_cover : BernsteinCertificate.intervalChainCheck (2999/1000) (344373767/114791256) (cells.map (fun c => (c.a,c.b))) = true := by decide +kernel
/-- The concrete compact certificate proves actual strict word entry at every
real parameter in the whole closed interval. The checker reconstructs every
state polynomial and the exact rational partition is kernel-checked. -/
theorem compact_entry {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x)
    (hr : x ≤ 344373767/114791256) :
    ∃ ds : List ℤ, Admissible ds ∧ |(run x (1,1) ds).1| < 3/(x-1) ∧
      |(run x (1,1) ds).2| < radiusV x := by
  apply checked_partition_entry (2999/1000) (344373767/114791256)
    (by norm_num) cells cells_cover cells_accepted
  · norm_num
    exact hl
  · norm_num
    exact hr

end ArithmeticTopology.CompactEntryData
#print axioms ArithmeticTopology.CompactEntryData.cells_accepted
#print axioms ArithmeticTopology.CompactEntryData.cells_cover
#print axioms ArithmeticTopology.CompactEntryData.compact_entry

#print axioms ArithmeticTopology.CompactEntryData.cells_shape
