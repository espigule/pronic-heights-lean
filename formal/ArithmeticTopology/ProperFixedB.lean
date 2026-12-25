import ArithmeticTopology.ProperUniformArcs

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformGuards
open ProperUniformModel ProperUniformArcs

private def certificate_fixed_B_first_lower (t : ℝ) : ℝ :=
    8737722954512357 + 5613058207152*t + 279623424*t^2 + 4096*t^3

theorem fixed_B_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (976562500000000)*(1) * (first_lower 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_first_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_first_lower]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_first_lower t := by
    unfold certificate_fixed_B_first_lower
    positivity
  have hd : (0 : ℝ) < (976562500000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_B_first_larger_reject (t : ℝ) : ℝ :=
    1 + 21112941329517536458396*(1-t)^4 + 84448916407674667461040*t*(1-t)^3 + 126669100793131051746152*t^2*(1-t)^2 + 84443217681291375043632*t^3*(1-t) + 21110091966317454103516*t^4

theorem fixed_B_first_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_larger_reject 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (244140625000000000000)*(1) * (first_larger_reject 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_first_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_first_larger_reject]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_first_larger_reject t := by
    unfold certificate_fixed_B_first_larger_reject
    positivity
  have hd : (0 : ℝ) < (244140625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_B_second_lower (t : ℝ) : ℝ :=
    2596625948844927791603 + 5964000447266372544*t + 550693587886592*t^2 + 17895899136*t^3 + 196608*t^4

theorem fixed_B_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (244140625000000000000)*(1) * (second_lower 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_second_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_second_lower]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_second_lower t := by
    unfold certificate_fixed_B_second_lower
    positivity
  have hd : (0 : ℝ) < (244140625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_B_second_larger_reject (t : ℝ) : ℝ :=
    1 + 40444704590295183857140056*(1-t)^5 + 201395832984682959307924200*t*(1-t)^4 + 401136170138892839348662320*t^2*(1-t)^3 + 399480558405653273019739280*t^3*(1-t)^2 + 198912415381883816393493880*t^4*(1-t) + 39616898720735607270584200*t^5

theorem fixed_B_second_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_larger_reject 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (7629394531250000000000000)*(1) * (second_larger_reject 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_second_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_second_larger_reject]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_second_larger_reject t := by
    unfold certificate_fixed_B_second_larger_reject
    positivity
  have hd : (0 : ℝ) < (7629394531250000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_B_third_lower (t : ℝ) : ℝ :=
    116465692172496667705359943 + 886826140286334977776080*t + 118331445159311633920*t^2 + 5911327750103040*t^3 + 129545994240*t^4 + 1048576*t^5

theorem fixed_B_third_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_lower 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (7629394531250000000000000)*(1) * (third_lower 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_third_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_third_lower]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_third_lower t := by
    unfold certificate_fixed_B_third_lower
    positivity
  have hd : (0 : ℝ) < (7629394531250000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_B_third_larger_reject (t : ℝ) : ℝ :=
    1 + 479864390806289426838541754550*(1-t)^6 + 2453455829883635235607922972772*t*(1-t)^5 + 5069238676298663364162043293770*t^2*(1-t)^4 + 5339684217446467464210062252920*t^3*(1-t)^3 + 2940213031289267724148963932650*t^4*(1-t)^2 + 750235310853346892649873255652*t^5*(1-t) + 54059259789229077318292723158*t^6

theorem fixed_B_third_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_larger_reject 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (762939453125000000000000000000)*(1) * (third_larger_reject 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_third_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_third_larger_reject]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_third_larger_reject t := by
    unfold certificate_fixed_B_third_larger_reject
    positivity
  have hd : (0 : ℝ) < (762939453125000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_B_fourth_lower (t : ℝ) : ℝ :=
    3530903671752192604411458245449 + 430879924490938825423327554528*t + 74841980971411299445251840*t^2 + 5040822173129716285440*t^3 + 165437010066472960*t^4 + 2657676689408*t^5 + 16777216*t^6

theorem fixed_B_fourth_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < fourth_lower 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (762939453125000000000000000000)*(1) * (fourth_lower 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_fourth_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_fourth_lower]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_fourth_lower t := by
    unfold certificate_fixed_B_fourth_lower
    positivity
  have hd : (0 : ℝ) < (762939453125000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_B_fourth_reject (t : ℝ) : ℝ :=
    1 + 15889029514238798665141478188270474228*(1-t)^7 + 110567387606752448577078561503953648732*t*(1-t)^6 + 329734565525890945764744030842036772900*t^2*(1-t)^5 + 546278046514623646478976544760461525420*t^3*(1-t)^4 + 542998249936275626012349176511172772380*t^4*(1-t)^3 + 323830931677722500109936103136173938516*t^5*(1-t)^2 + 107287591016501080081491566686963363020*t^6*(1-t) + 15233070193807855357735042827048963492*t^7

theorem fixed_B_fourth_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < fourth_reject 5 (fixedBX t) (fixedBR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (238418579101562500000000000000000000)*(1) * (fourth_reject 5 (fixedBX t) (fixedBR t)) = certificate_fixed_B_fourth_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedBR, certificate_fixed_B_fourth_reject]
    simp only [fixedBX_fraction]
    dsimp only [fixedBNumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_B_fourth_reject t := by
    unfold certificate_fixed_B_fourth_reject
    positivity
  have hd : (0 : ℝ) < (238418579101562500000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ProperUniformGuards
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_first_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_first_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_second_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_second_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_third_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_third_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_fourth_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_B_fourth_reject
