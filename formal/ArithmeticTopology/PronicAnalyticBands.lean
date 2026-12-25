import ArithmeticTopology.PronicPhasePartition
import ArithmeticTopology.PronicFixedSeamInterior
import ArithmeticTopology.CentralModelInterior

/-! The actual variable layers, fixed seams and central hierarchy cover
entire selected bands in all three analytic ranges. -/
noncomputable section
namespace ArithmeticTopology.PronicAnalyticBands
open PronicOuterWords PronicCentralWords

private theorem band {q : ℤ} {x : ℝ} {m : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 4≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hc : -(1:ℝ)/2≤T q x m → T q x m≤0 →
      (x:ℂ)∈interior (coreClosure (q*(q-1)))) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  rcases PronicPhasePartition.high_alternatives hq hx hxq.le hm hs ht with
    hi | ⟨hl,hr⟩ | ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact hi
  · exact PronicFixedSeamInterior.left_interior hq hx hxq hm hs hl hr
  · exact hc hl hr
  · exact PronicFixedSeamInterior.right_interior hq hx hxq hm hs ht hl hr

theorem depth4 {q : ℤ} {x : ℝ} {m : ℕ} (hq : 96≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 4≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) :=
  band (by omega) hx hxq hm hs ht (CentralModelInterior.depth4 hq hx hm)

theorem depth5 {q : ℤ} {x : ℝ} {m : ℕ} (hq : 16≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 5≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) :=
  band (by omega) hx hxq (by omega) hs ht (CentralModelInterior.depth5 hq hx hm)

theorem depth6 {q : ℤ} {x : ℝ} {m : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 6≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) :=
  band hq hx hxq (by omega) hs ht (CentralModelInterior.depth6 hq hx hm)

end ArithmeticTopology.PronicAnalyticBands
#print axioms ArithmeticTopology.PronicAnalyticBands.depth4
#print axioms ArithmeticTopology.PronicAnalyticBands.depth5
#print axioms ArithmeticTopology.PronicAnalyticBands.depth6
