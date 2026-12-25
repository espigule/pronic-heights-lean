import ArithmeticTopology.BinarySeparatorGeometry
import ArithmeticTopology.PolynomialWitness2

namespace ArithmeticTopology.BinarySeparatorRealization

theorem height1_separator : Classification.HasCoreSeparator 1 := by
  obtain ⟨c,hc,hlo,hhi,hL,hR⟩ := PolynomialWitness2.exists_core_in_region
  exact BinarySeparatorGeometry.separator_of_witness hc hlo hhi hL hR

end ArithmeticTopology.BinarySeparatorRealization
