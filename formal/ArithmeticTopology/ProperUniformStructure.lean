import ArithmeticTopology.ProperUniformArcs

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformGuards
open ProperUniformModel ProperUniformArcs

private def certificate_uniform_interval_order (q : ℝ) : ℝ :=
    62 +
    (q-6) * (35) +
    (q-6)^2 * (4)

theorem uniform_interval_order {q : ℝ}
    (hq : 6 ≤ q) :
    0 < (q^2-13/4*q-1) := by
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hshift : 0 ≤ q-6 := by linarith
  have hid : (4)*(1) * ((q^2-13/4*q-1)) = certificate_uniform_interval_order q := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, kappa, certificate_uniform_interval_order]
    field_simp [hqne]
    all_goals ring
  have hp : 0 < certificate_uniform_interval_order q := by
    unfold certificate_uniform_interval_order
    positivity
  have hd : (0 : ℝ) < (4)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_uniform_radial_margin (q : ℝ) : ℝ :=
    7 +
    (q-6) * (2)

theorem uniform_radial_margin {q : ℝ}
    (hq : 6 ≤ q) :
    0 < (q/2-5/4) := by
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hshift : 0 ≤ q-6 := by linarith
  have hid : (4)*(1) * ((q/2-5/4)) = certificate_uniform_radial_margin q := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, kappa, certificate_uniform_radial_margin]
    field_simp [hqne]
    all_goals ring
  have hp : 0 < certificate_uniform_radial_margin q := by
    unfold certificate_uniform_radial_margin
    positivity
  have hd : (0 : ℝ) < (4)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_uniform_positive_k (q : ℝ) : ℝ :=
    1113 +
    (q-6) * (614) +
    (q-6)^2 * (113) +
    (q-6)^3 * (7)

theorem uniform_positive_k {q : ℝ}
    (hq : 6 ≤ q) :
    0 < kappa q := by
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hshift : 0 ≤ q-6 := by linarith
  have hid : (8*q^3)*(1) * (kappa q) = certificate_uniform_positive_k q := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, kappa, certificate_uniform_positive_k]
    field_simp [hqne]
    all_goals ring
  have hp : 0 < certificate_uniform_positive_k q := by
    unfold certificate_uniform_positive_k
    positivity
  have hd : 0 < (8*q^3)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_uniform_connector_order (q : ℝ) : ℝ :=
    177 +
    (q-6) * (158) +
    (q-6)^2 * (39) +
    (q-6)^3 * (3)

theorem uniform_connector_order {q : ℝ}
    (hq : 6 ≤ q) :
    0 < (1+kappa q-3/2-1/(4*q)) := by
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hshift : 0 ≤ q-6 := by linarith
  have hid : (8*q^3)*(1) * ((1+kappa q-3/2-1/(4*q))) = certificate_uniform_connector_order q := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, kappa, certificate_uniform_connector_order]
    field_simp [hqne]
    all_goals ring
  have hp : 0 < certificate_uniform_connector_order q := by
    unfold certificate_uniform_connector_order
    positivity
  have hd : 0 < (8*q^3)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ProperUniformGuards
#print axioms ArithmeticTopology.ProperUniformGuards.uniform_interval_order
#print axioms ArithmeticTopology.ProperUniformGuards.uniform_radial_margin
#print axioms ArithmeticTopology.ProperUniformGuards.uniform_positive_k
#print axioms ArithmeticTopology.ProperUniformGuards.uniform_connector_order
