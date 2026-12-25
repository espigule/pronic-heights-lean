import ArithmeticTopology.SmallDiskRightGeometry
import ArithmeticTopology.PolynomialWitness4
import ArithmeticTopology.PolynomialWitness5
import ArithmeticTopology.PolynomialWitness6
import ArithmeticTopology.PolynomialWitness9
import ArithmeticTopology.PolynomialWitness10

namespace ArithmeticTopology.SmallDiskRightSeparators

theorem height3_separator : RightCoreSeparator.HasRightSeparator 3 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness4.exists_core_in_region
  exact SmallDiskRightGeometry.height3_separator_of_witness hc hT hL hR

theorem height4_separator : RightCoreSeparator.HasRightSeparator 4 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness5.exists_core_in_region
  exact SmallDiskRightGeometry.height4_separator_of_witness hc hT hL hR

theorem height5_separator : RightCoreSeparator.HasRightSeparator 5 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness6.exists_core_in_region
  exact SmallDiskRightGeometry.height5_separator_of_witness hc hT hL hR

theorem height8_separator : RightCoreSeparator.HasRightSeparator 8 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness9.exists_core_in_region
  exact SmallDiskRightGeometry.height8_separator_of_witness hc hT hL hR

theorem height9_separator : RightCoreSeparator.HasRightSeparator 9 := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness10.exists_core_in_region
  exact SmallDiskRightGeometry.height9_separator_of_witness hc hT hL hR

end ArithmeticTopology.SmallDiskRightSeparators

#print axioms ArithmeticTopology.SmallDiskRightSeparators.height3_separator
#print axioms ArithmeticTopology.SmallDiskRightSeparators.height4_separator
#print axioms ArithmeticTopology.SmallDiskRightSeparators.height5_separator
#print axioms ArithmeticTopology.SmallDiskRightSeparators.height8_separator
#print axioms ArithmeticTopology.SmallDiskRightSeparators.height9_separator
