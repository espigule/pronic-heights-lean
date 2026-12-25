import ArithmeticTopology.ProperUniformArcs

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformGuards
open ProperUniformModel ProperUniformArcs

private def certificate_fixed_D_first_lower (t : ℝ) : ℝ :=
    1 + 17806766843779028*(1-t)^3 + 47956705006033014*t*(1-t)^2 + 42704993824621644*t^2*(1-t) + 12552600750818658*t^3

theorem fixed_D_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 5 (fixedDX t) (fixedDR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (976562500000000)*(1) * (first_lower 5 (fixedDX t) (fixedDR t)) = certificate_fixed_D_first_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedDR, certificate_fixed_D_first_lower]
    simp only [fixedDX_fraction]
    dsimp only [fixedDNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_D_first_lower t := by
    unfold certificate_fixed_D_first_lower
    positivity
  have hd : (0 : ℝ) < (976562500000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_D_first_larger_reject (t : ℝ) : ℝ :=
    1 + 19707753695684301751516*(1-t)^4 + 80049983934685457470584*t*(1-t)^3 + 121645114023331750476856*t^2*(1-t)^2 + 81980576256935410640024*t^3*(1-t) + 20677593122334427852236*t^4

theorem fixed_D_first_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_larger_reject 5 (fixedDX t) (fixedDR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (244140625000000000000)*(1) * (first_larger_reject 5 (fixedDX t) (fixedDR t)) = certificate_fixed_D_first_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedDR, certificate_fixed_D_first_larger_reject]
    simp only [fixedDX_fraction]
    dsimp only [fixedDNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_D_first_larger_reject t := by
    unfold certificate_fixed_D_first_larger_reject
    positivity
  have hd : (0 : ℝ) < (244140625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_D_second_lower_plus_one (t : ℝ) : ℝ :=
    1 + 4787845441604205498482*(1-t)^4 + 15268668656267554029408*t*(1-t)^3 + 17407280646144415523132*t^2*(1-t)^2 + 8150038130424665859968*t^3*(1-t) + 1223680049213986897762*t^4

theorem fixed_D_second_lower_plus_one {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower_plus_one 5 (fixedDX t) (fixedDR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (244140625000000000000)*(1) * (second_lower_plus_one 5 (fixedDX t) (fixedDR t)) = certificate_fixed_D_second_lower_plus_one t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedDR, certificate_fixed_D_second_lower_plus_one]
    simp only [fixedDX_fraction]
    dsimp only [fixedDNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_D_second_lower_plus_one t := by
    unfold certificate_fixed_D_second_lower_plus_one
    positivity
  have hd : (0 : ℝ) < (244140625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_D_second_plus_any_third_reject (t : ℝ) : ℝ :=
    1 + 262676043395648977472191252667158*(1-t)^6 + 1358985289749423178746894689699008*t*(1-t)^5 + 2871168032204815761310666577546170*t^2*(1-t)^4 + 3148168777060483212047040584957760*t^3*(1-t)^3 + 1867191820096436578375094374428970*t^4*(1-t)^2 + 555679887701566025546690956277248*t^5*(1-t) + 61798052787980385769094625291718*t^6

theorem fixed_D_second_plus_any_third_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_plus_any_third_reject 5 (fixedDX t) (fixedDR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (762939453125000000000000000000)*(1) * (second_plus_any_third_reject 5 (fixedDX t) (fixedDR t)) = certificate_fixed_D_second_plus_any_third_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedDR, certificate_fixed_D_second_plus_any_third_reject]
    simp only [fixedDX_fraction]
    dsimp only [fixedDNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_D_second_plus_any_third_reject t := by
    unfold certificate_fixed_D_second_plus_any_third_reject
    positivity
  have hd : (0 : ℝ) < (762939453125000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_D_monotonicity_d2 (t : ℝ) : ℝ :=
    1 + 1205924287642*(1-t)^2 + 2368631282824*t*(1-t) + 1163252935482*t^2

theorem fixed_D_monotonicity_d2 {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < monotonicity_d2 5 (fixedDX t) (fixedDR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (15625000000)*(1) * (monotonicity_d2 5 (fixedDX t) (fixedDR t)) = certificate_fixed_D_monotonicity_d2 t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedDR, certificate_fixed_D_monotonicity_d2]
    simp only [fixedDX_fraction]
    dsimp only [fixedDNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_D_monotonicity_d2 t := by
    unfold certificate_fixed_D_monotonicity_d2
    positivity
  have hd : (0 : ℝ) < (15625000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ProperUniformGuards
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_D_first_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_D_first_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_D_second_lower_plus_one
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_D_second_plus_any_third_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_D_monotonicity_d2
