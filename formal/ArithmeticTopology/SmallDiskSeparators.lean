import ArithmeticTopology.SmallDiskSeparatorGeometry
import ArithmeticTopology.PolynomialWitness4
import ArithmeticTopology.PolynomialWitness5
import ArithmeticTopology.PolynomialWitness6
import ArithmeticTopology.PolynomialWitness9
import ArithmeticTopology.PolynomialWitness10

namespace ArithmeticTopology.SmallDiskSeparators

theorem height3_separator : Classification.HasCoreSeparator 3 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness4.exists_core_in_region
  exact SmallDiskSeparatorGeometry.height3_separator_of_witness hc hT hL hR

theorem height4_separator : Classification.HasCoreSeparator 4 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness5.exists_core_in_region
  exact SmallDiskSeparatorGeometry.height4_separator_of_witness hc hT hL hR

theorem height5_separator : Classification.HasCoreSeparator 5 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness6.exists_core_in_region
  exact SmallDiskSeparatorGeometry.height5_separator_of_witness hc hT hL hR

theorem height8_separator : Classification.HasCoreSeparator 8 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness9.exists_core_in_region
  exact SmallDiskSeparatorGeometry.height8_separator_of_witness hc hT hL hR

theorem height9_separator : Classification.HasCoreSeparator 9 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness10.exists_core_in_region
  exact SmallDiskSeparatorGeometry.height9_separator_of_witness hc hT hL hR

end ArithmeticTopology.SmallDiskSeparators
