import ArithmeticTopology.PronicLowChainInterior4
import ArithmeticTopology.PronicLowChainInterior5
import ArithmeticTopology.PronicLowChainInterior6
import ArithmeticTopology.PronicLowChainInterior7
import ArithmeticTopology.PronicLowPhasePartition

noncomputable section
namespace ArithmeticTopology.PronicLowBandInterior
open PronicOuterWords

theorem band {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q) (hq7 : q≤7)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  rcases PronicLowPhasePartition.alternatives hq hq7 hx hxq.le hm hs ht with
    hi | ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact hi
  · interval_cases q
    · exact PronicLowChainInterior.q4_left hx hxq hm hs ht hl hr
    · exact PronicLowChainInterior.q5_left hx hxq hm hs ht hl hr
    · exact PronicLowChainInterior.q6_left hx hxq hm hs ht hl hr
    · exact PronicLowChainInterior.q7_left hx hxq hm hs ht hl hr
  · interval_cases q
    · exact PronicLowChainInterior.q4_right hx hxq hm hs ht hl hr
    · exact PronicLowChainInterior.q5_right hx hxq hm hs ht hl hr
    · exact PronicLowChainInterior.q6_right hx hxq hm hs ht hl hr
    · exact PronicLowChainInterior.q7_right hx hxq hm hs ht hl hr

end ArithmeticTopology.PronicLowBandInterior
#print axioms ArithmeticTopology.PronicLowBandInterior.band
