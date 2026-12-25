import ArithmeticTopology.HeightTenWitness
import ArithmeticTopology.SmallSeparatorProper12
import ArithmeticTopology.BentGraphRightGeometry

noncomputable section
open Set
namespace ArithmeticTopology.HeightTenElevenRightSeparator
open HeightTenWitness BoundedEscapeChecker BentGraphSeparatorGeometry

/-- Both residual small heights use the original complete proper12 tree data. -/
theorem separator (h:ℤ) (hl:10≤h) (hu:h≤11) : RightCoreSeparator.HasRightSeparator h := by
  obtain ⟨c,hc,hx⟩ := exists_outer_witness
  have hA : Continuous lowerGraph := by unfold lowerGraph; fun_prop
  have hB : Continuous upperGraph := by unfold upperGraph; fun_prop
  refine BentGraphRightGeometry.right_separator_of_three_parts hA hB (T:=1/16) ?_ ?_ ?_ ?_
    (coreClosure_mono hl hc) (Or.inr hx)
    (y:=1) (GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)) ?_ ?_
  · intro t ht
    dsimp [lowerGraph,upperGraph]
    linarith [ht.2]
  · intro z hT hz hc
    apply SmallSeparatorProper12.arc0_excluded (t:=16*z.im^2)
      (by nlinarith [sq_nonneg z.im]) (by linarith) ?_ ?_ (coreClosure_mono hu hc)
    · rw [hz]; norm_num [lowerGraph,arcX,SmallSeparatorProper12.arc0]; ring
    · norm_num [arcT,SmallSeparatorProper12.arc0]; ring
  · intro z hT hL hR hc
    apply SmallSeparatorProper12.arc1_excluded (t:=(z.re-24959/6400)/(1/6400))
      (by dsimp [lowerGraph] at hL; nlinarith)
      (by dsimp [upperGraph] at hR; nlinarith) ?_ ?_ (coreClosure_mono hu hc)
    · norm_num [arcX,SmallSeparatorProper12.arc1]; ring
    · simpa [arcT,SmallSeparatorProper12.arc1] using hT
  · intro z hT hz hc
    by_cases hsmall : z.im^2≤2
    · apply SmallSeparatorProper12.arc2_excluded (t:=(z.im^2-1/16)/(31/16))
        (by nlinarith) (by nlinarith) ?_ ?_ (coreClosure_mono hu hc)
      · rw [hz]; norm_num [upperGraph,arcX,SmallSeparatorProper12.arc2]; ring
      · norm_num [arcT,SmallSeparatorProper12.arc2]; ring
    · exact upper_tail_excluded (by linarith) hz (coreClosure_mono hu hc)
  · norm_num [region,lowerGraph,upperGraph]
  · intro z hz
    rcases hz with hL | hU
    · dsimp [lowerGraph] at hL
      have hp := sq_nonneg z.im
      change 1 < z.re
      linarith [hL.2]
    · dsimp [upperGraph] at hU
      have hp := sq_nonneg z.im
      change 1 < z.re
      linarith

end ArithmeticTopology.HeightTenElevenRightSeparator

#print axioms ArithmeticTopology.HeightTenElevenRightSeparator.separator
