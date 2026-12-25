import ArithmeticTopology.ProperUniformArcs

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformGuards
open ProperUniformModel ProperUniformArcs

private def certificate_fixed_E_first_lower_plus_one (t : ℝ) : ℝ :=
    1351713976216529 + 12782706099112500*t + 1549444218750000*t^2 + 52734375000000*t^3

theorem fixed_E_first_lower_plus_one {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower_plus_one 5 (fixedEX t) (fixedER t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (976562500000000)*(1) * (first_lower_plus_one 5 (fixedEX t) (fixedER t)) = certificate_fixed_E_first_lower_plus_one t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedER, certificate_fixed_E_first_lower_plus_one]
    simp only [fixedEX_fraction]
    dsimp only [fixedENumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_E_first_lower_plus_one t := by
    unfold certificate_fixed_E_first_lower_plus_one
    positivity
  have hd : (0 : ℝ) < (976562500000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_E_first_larger_reject (t : ℝ) : ℝ :=
    1 + 19707753695684301751516*(1-t)^4 + 75442479334400706456064*t*(1-t)^3 + 106084783714608496359096*t^2*(1-t)^2 + 64473686560314580356064*t^3*(1-t) + 14117695867234988701516*t^4

theorem fixed_E_first_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_larger_reject 5 (fixedEX t) (fixedER t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (244140625000000000000)*(1) * (first_larger_reject 5 (fixedEX t) (fixedER t)) = certificate_fixed_E_first_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedER, certificate_fixed_E_first_larger_reject]
    simp only [fixedEX_fraction]
    dsimp only [fixedENumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_E_first_larger_reject t := by
    unfold certificate_fixed_E_first_larger_reject
    positivity
  have hd : (0 : ℝ) < (244140625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ProperUniformGuards
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_E_first_lower_plus_one
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_E_first_larger_reject
