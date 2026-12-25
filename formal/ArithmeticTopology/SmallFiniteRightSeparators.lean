import ArithmeticTopology.SmallSeparatorInteriorWitnesses
import ArithmeticTopology.GraphRightGeometry
import ArithmeticTopology.SmallSeparatorS14
import ArithmeticTopology.SmallSeparatorS15
import ArithmeticTopology.SmallSeparatorS16
import ArithmeticTopology.SmallSeparatorS17

noncomputable section
namespace ArithmeticTopology.SmallFiniteRightSeparators
open GraphSeparatorGeometry BoundedEscapeChecker

theorem s14_separator : RightCoreSeparator.HasRightSeparator 13 := by
  let L : ℝ→ℝ := fun T => (101/25)+(9/20)*T
  let R : ℝ→ℝ := fun _ => 17/4
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H := 1/4) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s14_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    apply SmallSeparatorS14.arc0_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS14.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS14.arc0]
      ring
  · intro t ht c hx hT
    apply SmallSeparatorS14.arc1_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS14.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS14.arc1]
  · intro t ht c hx hT
    apply SmallSeparatorS14.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS14.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS14.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem s15_separator : RightCoreSeparator.HasRightSeparator 14 := by
  let L : ℝ→ℝ := fun T => (441/100)+(8/25)*T
  let R : ℝ→ℝ := fun _ => 4477/1000
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H := 3/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s15_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    apply SmallSeparatorS15.arc0_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS15.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS15.arc0]
      ring
  · intro t ht c hx hT
    apply SmallSeparatorS15.arc1_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS15.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS15.arc1]
  · intro t ht c hx hT
    apply SmallSeparatorS15.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS15.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS15.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem s16_separator : RightCoreSeparator.HasRightSeparator 15 := by
  let L : ℝ→ℝ := fun T => (111/25)+(1/4)*T
  let R : ℝ→ℝ := fun _ => 47/10
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H := 9/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s16_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    apply SmallSeparatorS16.arc0_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS16.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS16.arc0]
      ring
  · intro t ht c hx hT
    apply SmallSeparatorS16.arc1_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS16.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS16.arc1]
  · intro t ht c hx hT
    apply SmallSeparatorS16.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS16.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS16.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem s17_separator : RightCoreSeparator.HasRightSeparator 16 := by
  let L : ℝ→ℝ := fun T => (4531/1000)+(2/5)*T
  let R : ℝ→ℝ := fun _ => 227/50
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H := 1/100) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s17_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    apply SmallSeparatorS17.arc0_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS17.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS17.arc0]
      ring
  · intro t ht c hx hT
    apply SmallSeparatorS17.arc1_excluded (t := t) ht.1 ht.2
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS17.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS17.arc1]
  · intro t ht c hx hT
    apply SmallSeparatorS17.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS17.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS17.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

end ArithmeticTopology.SmallFiniteRightSeparators

#print axioms ArithmeticTopology.SmallFiniteRightSeparators.s14_separator
#print axioms ArithmeticTopology.SmallFiniteRightSeparators.s15_separator
#print axioms ArithmeticTopology.SmallFiniteRightSeparators.s16_separator
#print axioms ArithmeticTopology.SmallFiniteRightSeparators.s17_separator
