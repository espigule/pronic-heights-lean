import ArithmeticTopology.HeightTwoEntryChecker
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoEntryData00
open IntegerTraceChecker HeightTwoEntryChecker
def cells : List Cell := [
  ⟨17267867552141610,17750014572998261,10000000000000000,[2,1,-1,-2]⟩,
  ⟨355000291459965220,355964570928680251,200000000000000000,[2,1,-1,-2,0]⟩,
  ⟨355964570928680251,358214556355681990,200000000000000000,[2,1,-1,-1,-2,-2]⟩,
  ⟨71642911271136398,72607190739851429,40000000000000000,[2,1,-1,-1,-2]⟩,
  ⟨1815179768496285725,1819197599615931688,1000000000000000000,[2,1,-1,-1,-2,0,-2]⟩,
  ⟨1819197599615931688,1820322592329432557,1000000000000000000,[2,1,-1,-1,-2,0,-2,0,-2]⟩,
  ⟨1820322592329432557,1821206515175754669,1000000000000000000,[2,1,-1,-1,-1,-2,-2,-2]⟩]
theorem cells_check : cells.all HeightTwoEntryChecker.check=true := by decide +kernel
end ArithmeticTopology.HeightTwoEntryData00
#print axioms ArithmeticTopology.HeightTwoEntryData00.cells_check
