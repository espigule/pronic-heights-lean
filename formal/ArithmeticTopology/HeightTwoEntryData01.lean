import ArithmeticTopology.HeightTwoEntryChecker
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoEntryData01
open IntegerTraceChecker HeightTwoEntryChecker
def cells : List Cell := [
  ⟨1821206515175754669,1824047794454901721,1000000000000000000,[2,1,-1,-1,-1,-2,-2,-2]⟩,
  ⟨1824047794454901721,1829988406276308076,1000000000000000000,[2,1,-1,-1,-1,-2,-2]⟩,
  ⟨914994203138154038,915929203781349299,500000000000000000,[2,1,-1,-1,-1,-2,-2,0]⟩,
  ⟨1831858407562698598,1835541586891970537,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-2]⟩,
  ⟨1835541586891970537,1836187305568210359,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-2,0,-2]⟩,
  ⟨1836187305568210359,1836381021171082305,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
theorem cells_check : cells.all HeightTwoEntryChecker.check=true := by decide +kernel
end ArithmeticTopology.HeightTwoEntryData01
#print axioms ArithmeticTopology.HeightTwoEntryData01.cells_check
