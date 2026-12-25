import ArithmeticTopology.BoundedSeparatorB01
import ArithmeticTopology.ParabolicSeparatorGeometry

namespace ArithmeticTopology.BoundedSeparatorB01Realization
open BoundedEscapeChecker BoundedSeparatorB01

/-- The complete B01 certificate separates the actual height23 core. -/
theorem height_twenty_three_separator : Classification.HasCoreSeparator 23 := by
  apply ParabolicSeparatorGeometry.b01_separator_of_arcs
  · intro t ht c hx hT
    apply arc0_excluded ht.1 ht.2
    · rw [hx]
      norm_num [arcX,arc0]
      ring
    · rw [hT]
      norm_num [arcT,arc0]
      ring
  · intro t ht c hx hT
    apply arc1_excluded ht.1 ht.2
    · rw [hx]
      norm_num [arcX,arc1]
      ring
    · rw [hT]
      norm_num [arcT,arc1]
  · intro t ht c hx hT
    apply arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hx]
      norm_num [arcX,arc2]
    · rw [hT]
      norm_num [arcT,arc2]
      ring

theorem height_twenty_three_not_connected : ¬ IsConnected (coreClosure 23) :=
  Classification.core_separator_not_connected height_twenty_three_separator

end ArithmeticTopology.BoundedSeparatorB01Realization

#print axioms ArithmeticTopology.BoundedSeparatorB01Realization.height_twenty_three_separator
#print axioms ArithmeticTopology.BoundedSeparatorB01Realization.height_twenty_three_not_connected
