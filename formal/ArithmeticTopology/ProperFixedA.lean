import ArithmeticTopology.ProperUniformArcs

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformGuards
open ProperUniformModel ProperUniformArcs

private def certificate_fixed_A_first_lower (t : ℝ) : ℝ :=
    1024798140048185021 + 67092323109352932*t + 324445341307248*t^2 + 460815199424*t^3

theorem fixed_A_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (122070312500000000)*(1) * (first_lower 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_first_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_first_lower]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_first_lower t := by
    unfold certificate_fixed_A_first_lower
    positivity
  have hd : (0 : ℝ) < (122070312500000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_A_first_larger_reject (t : ℝ) : ℝ :=
    1 + 13272020889787111011792316*(1-t)^4 + 53013681668028489663942816*t*(1-t)^3 + 79406897524176132128793944*t^2*(1-t)^2 + 52860825087561223564194496*t^3*(1-t) + 13195588330948460286498124*t^4

theorem fixed_A_first_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_larger_reject 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (152587890625000000000000)*(1) * (first_larger_reject 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_first_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_first_larger_reject]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_first_larger_reject t := by
    unfold certificate_fixed_A_first_larger_reject
    positivity
  have hd : (0 : ℝ) < (152587890625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_A_second_lower (t : ℝ) : ℝ :=
    1359052285885229639457683 + 261238998434770548226448*t + 2590831157054852280608*t^2 + 9091873015028734208*t^3 + 10678009801052928*t^4

theorem fixed_A_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (152587890625000000000000)*(1) * (second_lower 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_second_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_second_lower]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_second_lower t := by
    unfold certificate_fixed_A_second_lower
    positivity
  have hd : (0 : ℝ) < (152587890625000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_A_second_larger_reject (t : ℝ) : ℝ :=
    1 + 218949720282268144560237639048*(1-t)^5 + 1003839911277960071792973789420*t*(1-t)^4 + 1824221455726165051140609530240*t^2*(1-t)^3 + 1639111788460958399906264791240*t^3*(1-t)^2 + 726170225602650041453065028120*t^4*(1-t) + 126389701844672449553562678124*t^5

theorem fixed_A_second_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_larger_reject 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (23841857910156250000000000000)*(1) * (second_larger_reject 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_second_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_second_larger_reject]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_second_larger_reject t := by
    unfold certificate_fixed_A_second_larger_reject
    positivity
  have hd : (0 : ℝ) < (23841857910156250000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_A_third_lower (t : ℝ) : ℝ :=
    253623608228241625166324860951 + 108609610536574583039464405820*t + 1711637530045987303909236960*t^2 + 10403875426405860097453440*t^3 + 27841271169308342926080*t^4 + 27492315901110938624*t^5

theorem fixed_A_third_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_lower 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (23841857910156250000000000000)*(1) * (third_lower 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_third_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_third_lower]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_third_lower t := by
    unfold certificate_fixed_A_third_lower
    positivity
  have hd : (0 : ℝ) < (23841857910156250000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_A_third_larger_reject (t : ℝ) : ℝ :=
    1 + 53664091881278568182814340524479558*(1-t)^6 + 277566984294540075560333866562214204*t*(1-t)^5 + 581144727953032006739938750702216610*t^2*(1-t)^4 + 622171178141476532205917176863757480*t^3*(1-t)^3 + 350353531538086101841004867597365610*t^4*(1-t)^2 + 92922070042940691939879311202881244*t^5*(1-t) + 7497881106348272294352214914859374*t^6

theorem fixed_A_third_larger_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_larger_reject 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (11920928955078125000000000000000000)*(1) * (third_larger_reject 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_third_larger_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_third_larger_reject]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_third_larger_reject t := by
    unfold certificate_fixed_A_third_larger_reject
    positivity
  have hd : (0 : ℝ) < (11920928955078125000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_A_fourth_lower (t : ℝ) : ℝ :=
    1269386855146970977341909475520441 + 52118789433253690177177176584663144*t + 1762320099933915507015474241661040*t^2 + 19773352306421556785970812558080*t^3 + 99894373687198237716535555840*t^4 + 235900973379350606545250304*t^5 + 212350648020180889931776*t^6

theorem fixed_A_fourth_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < fourth_lower 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (11920928955078125000000000000000000)*(1) * (fourth_lower 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_fourth_lower t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_fourth_lower]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_fourth_lower t := by
    unfold certificate_fixed_A_fourth_lower
    positivity
  have hd : (0 : ℝ) < (11920928955078125000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed_A_fourth_reject (t : ℝ) : ℝ :=
    1 + 3468947288467870545190302408663520096156*(1-t)^7 + 1245608148324038582700253739976387552561128*t*(1-t)^6 + 7417285150524469843763808593924618388042804*t^2*(1-t)^5 + 18523768755315777150472080350676163166051840*t^3*(1-t)^4 + 24712973069728078339362466501959103708934340*t^4*(1-t)^3 + 18557883848522809683917212806605758656628104*t^5*(1-t)^2 + 7434864015421520429721475406056136056421868*t^6*(1-t) + 1241330430799906145714177983458630799140624*t^7

theorem fixed_A_fourth_reject {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < fourth_reject 5 (fixedAX t) (fixedAR t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (18626451492309570312500000000000000000000)*(1) * (fourth_reject 5 (fixedAX t) (fixedAR t)) = certificate_fixed_A_fourth_reject t := by
    dsimp only [Q, H, d1, d2, d3, d4, V1, S1, V2, S2, V3, S3, V4, S4, S3max, first_lower, first_larger_reject, second_lower, second_larger_reject, third_lower, third_larger_reject, fourth_lower, fourth_reject, third_lower_plus_one, second_lower_plus_one, second_plus_any_third_reject, first_lower_plus_one, monotonicity_d2, fixedAR, certificate_fixed_A_fourth_reject]
    simp only [fixedAX_fraction]
    dsimp only [fixedANumerator]
    field_simp
    all_goals ring
  have hp : 0 < certificate_fixed_A_fourth_reject t := by
    unfold certificate_fixed_A_fourth_reject
    positivity
  have hd : (0 : ℝ) < (18626451492309570312500000000000000000000)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.ProperUniformGuards
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_first_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_first_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_second_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_second_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_third_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_third_larger_reject
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_fourth_lower
#print axioms ArithmeticTopology.ProperUniformGuards.fixed_A_fourth_reject
