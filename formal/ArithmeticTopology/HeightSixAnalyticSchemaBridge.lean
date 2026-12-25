import ArithmeticTopology.HeightSixAnalyticBounds
import ArithmeticTopology.AnalyticReturnSchema

/-! The checked decision-tree conclusion supplies the buffered return words
required by complex parameter persistence. -/
noncomputable section
namespace ArithmeticTopology.HeightSixAnalyticWords
open BivariateInteger LinearHalfplaneCertificate AnalyticReturnSchema
open HeightSixJetPerturbation

theorem covered_returns {x : ℝ} (hx : 1 < x) (s : ℝ × ℝ)
    (hc : Covered x (denom x*s.1) (denom x*s.2)) :
    ∃ ds : List ℤ, (∀ d ∈ ds, |d| ≤ 6) ∧ 0 < ds.length ∧ ds.length ≤ 7 ∧
      ∀ t : ℝ × ℝ, close (1/1000000) t
        (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d:ℝ)) ds s) → t ∈ K x := by
  obtain ⟨ds,hn0,hn7,hd,hp,hm,hv,hw⟩ := hc
  simp only [Holds,pUpper,pLower,vUpper,vLower,eval_padded,Int.cast_one,Int.cast_zero,
    Int.cast_neg,Int.cast_natCast,one_mul,zero_mul,zero_add,add_zero,neg_mul] at hp hm hv hw
  refine ⟨ds,hd,hn0,hn7,normalized_return hx ds hn7 s hp hm hv ?_⟩
  simpa only [sub_eq_add_neg,neg_mul] using hw

theorem source_holds {x : ℝ} (hx : 1 < x) {s : ℝ × ℝ} (hs : s ∈ K x) :
    Holds ⟨1,0,padded sourceP⟩ x (denom x*s.1) (denom x*s.2) ∧
    Holds ⟨-1,0,padded sourceP⟩ x (denom x*s.1) (denom x*s.2) ∧
    Holds ⟨0,1,padded sourceV⟩ x (denom x*s.1) (denom x*s.2) ∧
    Holds ⟨0,-1,padded sourceV⟩ x (denom x*s.1) (denom x*s.2) := by
  simpa only [Holds,eval_padded,Int.cast_one,Int.cast_zero,Int.cast_neg,
    one_mul,zero_mul,zero_add,add_zero,neg_mul] using source_bounds hx hs

end ArithmeticTopology.HeightSixAnalyticWords
#print axioms ArithmeticTopology.HeightSixAnalyticWords.covered_returns
#print axioms ArithmeticTopology.HeightSixAnalyticWords.source_holds
