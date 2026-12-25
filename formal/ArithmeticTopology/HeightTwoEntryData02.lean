import ArithmeticTopology.HeightTwoEntryChecker
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoEntryData02
open IntegerTraceChecker HeightTwoEntryChecker
def cells : List Cell := [
  ⟨1836381021171082305,1836405946121677758,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2,-2,0,2,2,2]⟩,
  ⟨918202973060838879,918481091517894226,500000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2,-2]⟩,
  ⟨1836962183035788452,1837833897602678345,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2]⟩,
  ⟨367566779520535669,367627384438043252,200000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-2,0]⟩,
  ⟨1838136922190216260,1838689008082579859,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-2]⟩,
  ⟨1838689008082579859,1838792783626257227,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-2,0,-2]⟩,
  ⟨1838792783626257227,1838819765267613343,1000000000000000000,[2,1,-1,-1,-1,-2,-1,-1,-2,-1,-2,0,-2,0,-2]⟩]
theorem cells_check : cells.all HeightTwoEntryChecker.check=true := by decide +kernel
end ArithmeticTopology.HeightTwoEntryData02
#print axioms ArithmeticTopology.HeightTwoEntryData02.cells_check
