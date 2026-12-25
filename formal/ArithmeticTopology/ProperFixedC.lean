import ArithmeticTopology.ProperUniformArcs

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformGuards
open ProperUniformModel ProperUniformArcs

private def certificate_fixed_C_first_lower (t : ℝ) : ℝ :=
    8743336292347029 + 3687444973167930*t + 120658549652700*t^2 + 1160935651000*t^3

theorem fixed_C_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 5 (fixedCX t) (fixedCR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (976562500000000)*(1) * (first_lower 5 (fixedCX t) (fixedCR t)) = certificate_fixed_C_first_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedCR, certificate_fixed_C_first_lower]
    simp only [fixedCX_fraction]
    dsimp only [fixedCNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_C_first_lower t := by
    unfold certificate_fixed_C_first_lower
    positivity
  have hd : (0 : ℝ) < (976562500000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_C_first_larger_reject (t : ℝ) : ℝ :=
    1 + 21110091966317454103516*(1-t)^4 + 84139821354789310366584*t*(1-t)^3 + 125631053203994536812856*t^2*(1-t)^2 + 83278953542158184432024*t^3*(1-t) + 20677593122334427852236*t^4

theorem fixed_C_first_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_larger_reject 5 (fixedCX t) (fixedCR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (244140625000000000000)*(1) * (first_larger_reject 5 (fixedCX t) (fixedCR t)) = certificate_fixed_C_first_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedCR, certificate_fixed_C_first_larger_reject]
    simp only [fixedCX_fraction]
    dsimp only [fixedCNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_C_first_larger_reject t := by
    unfold certificate_fixed_C_first_larger_reject
    positivity
  have hd : (0 : ℝ) < (244140625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_C_second_lower (t : ℝ) : ℝ :=
    2602590500003678146483 + 2346899914084988547480*t + 170105273319344665800*t^2 + 4346900645524508000*t^3 + 36604301076030000*t^4

theorem fixed_C_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 5 (fixedCX t) (fixedCR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (244140625000000000000)*(1) * (second_lower 5 (fixedCX t) (fixedCR t)) = certificate_fixed_C_second_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedCR, certificate_fixed_C_second_lower]
    simp only [fixedCX_fraction]
    dsimp only [fixedCNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_C_second_lower t := by
    unfold certificate_fixed_C_second_lower
    positivity
  have hd : (0 : ℝ) < (244140625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_C_second_larger_reject (t : ℝ) : ℝ :=
    1 + 39616898720735607270584200*(1-t)^5 + 177306791854664920507860450*t*(1-t)^4 + 302037748085847146338920800*t^2*(1-t)^3 + 237726243974276524960131700*t^3*(1-t)^2 + 80465423668935565924071800*t^4*(1-t) + 7086906409508771040484650*t^5

theorem fixed_C_second_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_larger_reject 5 (fixedCX t) (fixedCR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (7629394531250000000000000)*(1) * (second_larger_reject 5 (fixedCX t) (fixedCR t)) = certificate_fixed_C_second_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedCR, certificate_fixed_C_second_larger_reject]
    simp only [fixedCX_fraction]
    dsimp only [fixedCNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_C_second_larger_reject t := by
    unfold certificate_fixed_C_second_larger_reject
    positivity
  have hd : (0 : ℝ) < (7629394531250000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_C_third_lower_plus_one (t : ℝ) : ℝ :=
    542278309807588041915799 + 54605919888996943970060550*t + 12017012640321306736679000*t^2 + 724306172404901215310000*t^3 + 16493837057690657950000*t^4 + 128237068103025100000*t^5

theorem fixed_C_third_lower_plus_one {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_lower_plus_one 5 (fixedCX t) (fixedCR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (7629394531250000000000000)*(1) * (third_lower_plus_one 5 (fixedCX t) (fixedCR t)) = certificate_fixed_C_third_lower_plus_one t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedCR, certificate_fixed_C_third_lower_plus_one]
    simp only [fixedCX_fraction]
    dsimp only [fixedCNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_C_third_lower_plus_one t := by
    unfold certificate_fixed_C_third_lower_plus_one
    positivity
  have hd : (0 : ℝ) < (7629394531250000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_C_third_larger_reject (t : ℝ) : ℝ :=
    1 + 54059259789229077318292723158*(1-t)^6 + 120403024498407645858385594179008*t*(1-t)^5 + 609828415491901962335013795906170*t^2*(1-t)^4 + 1236484373479345709788838478717760*t^3*(1-t)^3 + 1253697015745393720700822349508970*t^4*(1-t)^2 + 635563641346792819723559416533248*t^5*(1-t) + 128871547479689677494835250291718*t^6

theorem fixed_C_third_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_larger_reject 5 (fixedCX t) (fixedCR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (762939453125000000000000000000)*(1) * (third_larger_reject 5 (fixedCX t) (fixedCR t)) = certificate_fixed_C_third_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedCR, certificate_fixed_C_third_larger_reject]
    simp only [fixedCX_fraction]
    dsimp only [fixedCNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_C_third_larger_reject t := by
    unfold certificate_fixed_C_third_larger_reject
    positivity
  have hd : (0 : ℝ) < (762939453125000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ProperUniformGuards
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_C_first_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_C_first_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_C_second_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_C_second_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_C_third_lower_plus_one
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_C_third_larger_reject
