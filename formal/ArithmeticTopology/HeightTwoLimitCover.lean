import ArithmeticTopology.HeightTwoLimitChecker
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace ArithmeticTopology.HeightTwoLimitCover
open CompactEntryChecker HeightTwoLimitChecker
def upperPhase : ℚ := (175001133462761459/250000000000000000)
def cells : List Cell := [
  ⟨(9/80),(29772060045503473/250000000000000000),[-1,-2,0,-2,0,-2]⟩,
  ⟨(29772060045503473/250000000000000000),(1119975045286971/7812500000000000),[-1,-2,0,-2]⟩,
  ⟨(1119975045286971/7812500000000000),(68594131593216877/250000000000000000),[-1,-2]⟩,
  ⟨(68594131593216877/250000000000000000),(353432041256857209/1000000000000000000),[-2,0]⟩,
  ⟨(353432041256857209/1000000000000000000),(551958286755242357/1000000000000000000),[-2]⟩,
  ⟨(551958286755242357/1000000000000000000),(679642830735877029/1000000000000000000),[-2,-2]⟩,
  ⟨(679642830735877029/1000000000000000000),(688610819447692429/1000000000000000000),[-2,-2,0,2,2,2]⟩,
  ⟨(688610819447692429/1000000000000000000),(175001133462761459/250000000000000000),[-2,-2,0,2,2]⟩]
def suffixes : List (List ℤ) := [[-1,-2,0,-2,0,-2],[-1,-2,0,-2],[-1,-2],[-2,0],[-2],[-2,-2],[-2,-2,0,2,2,2],[-2,-2,0,2,2]]
theorem cells_check : cells.all HeightTwoLimitChecker.check=true := by decide +kernel
theorem interval_chain : BernsteinCertificate.intervalChainCheck (9/80) upperPhase (cells.map (fun c => (c.a,c.b)))=true := by decide +kernel
theorem phase_cover {r t : ℝ} (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ))
    (htl : 9/80≤t) (hth : t≤(9/80)*r^3) :
    ∃ds:List ℤ, ds∈suffixes ∧ HeightTwoDiamond.Admissible ds ∧ ds.length≤6 ∧
      norm (CentralWords.run r (limitingState r t) ds)≤1-(mu:ℝ) := by
  have hr0 : 0≤r := by
    have hh : (0:ℝ)≤(rhoLo:ℝ) := by norm_num [rhoLo]
    linarith
  have htU : t≤(upperPhase:ℝ) := by
    calc
      t≤(9/80)*r^3 := hth
      _ ≤ (9/80:ℝ)*(rhoHi:ℝ)^3 := by gcongr
      _ ≤ (upperPhase:ℝ) := by norm_num [rhoHi,upperPhase]
  obtain ⟨p,hp,hpl,hpr⟩ := BernsteinCertificate.chain_covers_closed
    (9/80) upperPhase (by norm_num [upperPhase]) _ interval_chain t (by norm_num; exact htl) htU
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
  have hh := HeightTwoLimitChecker.check_sound c
    ((List.all_eq_true.mp cells_check) c hc) hrl hrh hpl hpr
  refine ⟨c.word,?_,hh⟩
  have hm : c.word∈cells.map Cell.word := List.mem_map.mpr ⟨c,hc,rfl⟩
  simpa only [cells,suffixes,List.map_cons,List.map_nil] using hm
end ArithmeticTopology.HeightTwoLimitCover
#print axioms ArithmeticTopology.HeightTwoLimitCover.cells_check
#print axioms ArithmeticTopology.HeightTwoLimitCover.interval_chain
#print axioms ArithmeticTopology.HeightTwoLimitCover.phase_cover
