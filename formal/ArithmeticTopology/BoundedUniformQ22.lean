import ArithmeticTopology.BoundedUniformRational

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.BoundedUniformGuards
open BoundedUniformModel

private def certificate_fixed22_left_first_lower (t : ℝ) : ℝ :=
    70544055166212772009 + 78911183992258800*t + 3386371855104*t^2 + 37933056*t^3

theorem fixed22_left_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (158239190914433024)*(1) * (first_lower 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t)) = certificate_fixed22_left_first_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_left_first_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_left_first_lower t := by
    unfold certificate_fixed22_left_first_lower
    positivity
  have hd : (0 : ℝ) < (158239190914433024)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_left_first_upper (t : ℝ) : ℝ :=
    1 + 69007550382159100758*(1-t)^3 + 206957162659145216274*t*(1-t)^2 + 206891670939312200994*t^2*(1-t) + 68942058662288152422*t^3

theorem fixed22_left_first_upper {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_upper 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (158239190914433024)*(1) * (first_upper 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t)) = certificate_fixed22_left_first_upper t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_left_first_upper]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_left_first_upper t := by
    unfold certificate_fixed22_left_first_upper
    positivity
  have hd : (0 : ℝ) < (158239190914433024)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_left_reject_first_larger (t : ℝ) : ℝ :=
    1 + 2091322035819153245057222620*(1-t)^4 + 8364307698618896221539432880*t*(1-t)^3 + 12544990759780085429515508712*t^2*(1-t)^2 + 8362346566976191379724216880*t^3*(1-t) + 2090341469995848888454397980*t^4

theorem fixed22_left_reject_first_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_first_larger 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (215671155821681003462656)*(1) * (reject_first_larger 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t)) = certificate_fixed22_left_reject_first_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_left_reject_first_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_left_reject_first_larger t := by
    unfold certificate_fixed22_left_reject_first_larger
    positivity
  have hd : (0 : ℝ) < (215671155821681003462656)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_left_second_lower (t : ℝ) : ℝ :=
    94779584181102357703566371 + 1188615293794317929342400*t + 126930564969636782592*t^2 + 3955495548469248*t^3 + 38236520448*t^4

theorem fixed22_left_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (215671155821681003462656)*(1) * (second_lower 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t)) = certificate_fixed22_left_second_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_left_second_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_left_second_lower t := by
    unfold certificate_fixed22_left_second_lower
    positivity
  have hd : (0 : ℝ) < (215671155821681003462656)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_left_reject_second_larger (t : ℝ) : ℝ :=
    1 + 457136714187059482476167414708902*(1-t)^5 + 2285723992690875131527182887131310*t*(1-t)^4 + 4571528640499725140756014266863164*t^2*(1-t)^3 + 4571609107207692941532803737714972*t^3*(1-t)^2 + 2285844692744413101340132669265150*t^4*(1-t) + 457176947532629651508045235700758*t^5

theorem fixed22_left_reject_second_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_larger 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (36743463475028149197925777408)*(1) * (reject_second_larger 22 (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t)) = certificate_fixed22_left_reject_second_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_left_reject_second_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_left_reject_second_larger t := by
    unfold certificate_fixed22_left_reject_second_larger
    positivity
  have hd : (0 : ℝ) < (36743463475028149197925777408)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_left_third_lower (t : ℝ) : ℝ :=
    1 + 269847372636016528757173880152*(1-t)^5 + 1348176694520028982500522092360*t*(1-t)^4 + 2694422472394693589703742960048*t^2*(1-t)^3 + 2692680993259396628611025469136*t^3*(1-t)^2 + 1345564484235218959653521582840*t^4*(1-t) + 268976641486503471285381151720*t^5

theorem fixed22_left_third_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_lower 22 (1/8:ℝ) (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (36743463475028149197925777408)*(1) * (third_lower 22 (1/8:ℝ) (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t)) = certificate_fixed22_left_third_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_left_third_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_left_third_lower t := by
    unfold certificate_fixed22_left_third_lower
    positivity
  have hd : (0 : ℝ) < (36743463475028149197925777408)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_left_reject_third (t : ℝ) : ℝ :=
    1 + 787475072996212381478874708943931677738*(1-t)^6 + 5004098106489460513547198882582984988828*t*(1-t)^5 + 13208389497440647434533428113992338375062*t^2*(1-t)^4 + 18542078385258785414871359982981003477896*t^3*(1-t)^3 + 14604753141083872699139370950679062106294*t^4*(1-t)^2 + 6121189021683950612180693527299493579548*t^5*(1-t) + 1066747801911464025447571424664462391498*t^6

theorem fixed22_left_reject_third {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_third 22 (1/8:ℝ) (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (100158566165017531560835501527138304)*(1) * (reject_third 22 (1/8:ℝ) (((1/4:ℝ)*t)-(1/8:ℝ)+1/16) ((1/4:ℝ)*t)) = certificate_fixed22_left_reject_third t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_left_reject_third]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_left_reject_third t := by
    unfold certificate_fixed22_left_reject_third
    positivity
  have hd : (0 : ℝ) < (100158566165017531560835501527138304)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_top_first_lower (t : ℝ) : ℝ :=
    70622969736614818969 + 131529928082946960*t + 9406904595200*t^2 + 175616000*t^3

theorem fixed22_top_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 22 (3/16+14/16*t) (1/4:ℝ) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (158239190914433024)*(1) * (first_lower 22 (3/16+14/16*t) (1/4:ℝ)) = certificate_fixed22_top_first_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_top_first_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_top_first_lower t := by
    unfold certificate_fixed22_top_first_lower
    positivity
  have hd : (0 : ℝ) < (158239190914433024)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_top_first_upper (t : ℝ) : ℝ :=
    1 + 68942058662288152422*(1-t)^3 + 206717017732784884386*t*(1-t)^2 + 206607850499219954706*t^2*(1-t) + 68832891428547606742*t^3

theorem fixed22_top_first_upper {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_upper 22 (3/16+14/16*t) (1/4:ℝ) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (158239190914433024)*(1) * (first_upper 22 (3/16+14/16*t) (1/4:ℝ)) = certificate_fixed22_top_first_upper t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_top_first_upper]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_top_first_upper t := by
    unfold certificate_fixed22_top_first_upper
    positivity
  have hd : (0 : ℝ) < (158239190914433024)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_top_reject_first_larger (t : ℝ) : ℝ :=
    1 + 2090341469995848888454397980*(1-t)^4 + 8357842249214618885531963440*t*(1-t)^3 + 12531477446704128815954456040*t^2*(1-t)^2 + 8350794025726964417610869680*t^3*(1-t) + 2086817358241605303699099100*t^4

theorem fixed22_top_reject_first_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_first_larger 22 (3/16+14/16*t) (1/4:ℝ) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (215671155821681003462656)*(1) * (reject_first_larger 22 (3/16+14/16*t) (1/4:ℝ)) = certificate_fixed22_top_reject_first_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_top_reject_first_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_top_reject_first_larger t := by
    unfold certificate_fixed22_top_reject_first_larger
    positivity
  have hd : (0 : ℝ) < (215671155821681003462656)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_top_second_lower (t : ℝ) : ℝ :=
    95968326409417179054681059 + 3870601058768453098582080*t + 496989735362055488000*t^2 + 21071466293248000*t^3 + 295034880000*t^4

theorem fixed22_top_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 22 (3/16+14/16*t) (1/4:ℝ) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (215671155821681003462656)*(1) * (second_lower 22 (3/16+14/16*t) (1/4:ℝ)) = certificate_fixed22_top_second_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_top_second_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_top_second_lower t := by
    unfold certificate_fixed22_top_second_lower
    positivity
  have hd : (0 : ℝ) < (215671155821681003462656)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_top_reject_second_larger (t : ℝ) : ℝ :=
    1 + 457176947532629651508045235700758*(1-t)^5 + 2271138935229154924665571793802110*t*(1-t)^4 + 4512783552213459150460299603237660*t^2*(1-t)^3 + 4483286520411359644388290351555900*t^3*(1-t)^2 + 2226893387435808082595038710903470*t^4*(1-t) + 442428431541382315454448226883878*t^5

theorem fixed22_top_reject_second_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_larger 22 (3/16+14/16*t) (1/4:ℝ) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (36743463475028149197925777408)*(1) * (reject_second_larger 22 (3/16+14/16*t) (1/4:ℝ)) = certificate_fixed22_top_reject_second_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_top_reject_second_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_top_reject_second_larger t := by
    unfold certificate_fixed22_top_reject_second_larger
    positivity
  have hd : (0 : ℝ) < (36743463475028149197925777408)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_top_third_lower (t : ℝ) : ℝ :=
    268976641486503471285381151721 + 14811408503880757202765873725680*t + 2716231087940775913460288000*t^2 + 180425552473682381824000*t^3 + 5195922704179200000*t^4 + 55073177600000*t^5

theorem fixed22_top_third_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_lower 22 (1/8:ℝ) (3/16+14/16*t) (1/4:ℝ) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (36743463475028149197925777408)*(1) * (third_lower 22 (1/8:ℝ) (3/16+14/16*t) (1/4:ℝ)) = certificate_fixed22_top_third_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_top_third_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_top_third_lower t := by
    unfold certificate_fixed22_top_third_lower
    positivity
  have hd : (0 : ℝ) < (36743463475028149197925777408)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_top_reject_third (t : ℝ) : ℝ :=
    1 + 1066747801911464025447571424664462391498*(1-t)^6 + 5492039503371552261495976171899890055708*t*(1-t)^5 + 11458764098132825928293009417668654418870*t^2*(1-t)^4 + 12249617377441512329028199283588256340360*t^3*(1-t)^3 + 6915445548570284989742881250269845272470*t^4*(1-t)^2 + 1857384651958359532419709839244498469788*t^5*(1-t) + 158084084156849179460268997232402783018*t^6

theorem fixed22_top_reject_third {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_third 22 (1/8:ℝ) (3/16+14/16*t) (1/4:ℝ) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (100158566165017531560835501527138304)*(1) * (reject_third 22 (1/8:ℝ) (3/16+14/16*t) (1/4:ℝ)) = certificate_fixed22_top_reject_third t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_top_reject_third]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_top_reject_third t := by
    unfold certificate_fixed22_top_reject_third
    positivity
  have hd : (0 : ℝ) < (100158566165017531560835501527138304)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_right_first_lower (t : ℝ) : ℝ :=
    70713166110521827609 + 41342032043212560*t + 929207485184*t^2 + 5451776*t^3

theorem fixed22_right_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 22 (17/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (158239190914433024)*(1) * (first_lower 22 (17/16) ((1/4:ℝ)*t)) = certificate_fixed22_right_first_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_right_first_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_right_first_lower t := by
    unfold certificate_fixed22_right_first_lower
    positivity
  have hd : (0 : ℝ) < (158239190914433024)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_right_first_upper (t : ℝ) : ℝ :=
    1 + 68867203065814870758*(1-t)^3 + 206567298447171731874*t*(1-t)^2 + 206532986809909919634*t^2*(1-t) + 68832891428547606742*t^3

theorem fixed22_right_first_upper {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_upper 22 (17/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (158239190914433024)*(1) * (first_upper 22 (17/16) ((1/4:ℝ)*t)) = certificate_fixed22_right_first_upper t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_right_first_upper]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_right_first_upper t := by
    unfold certificate_fixed22_right_first_upper
    positivity
  have hd : (0 : ℝ) < (158239190914433024)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_right_reject_first_larger (t : ℝ) : ℝ :=
    1 + 2086791489013904777488891420*(1-t)^4 + 8347191845570603589860403760*t*(1-t)^3 + 12520826582341581415197403112*t^2*(1-t)^2 + 8347243584026487909403527600*t^3*(1-t) + 2086817358241605303699099100*t^4

theorem fixed22_right_reject_first_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_first_larger 22 (17/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (215671155821681003462656)*(1) * (reject_first_larger 22 (17/16) ((1/4:ℝ)*t)) = certificate_fixed22_right_reject_first_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_right_reject_first_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_right_reject_first_larger t := by
    unfold certificate_fixed22_right_reject_first_larger
    positivity
  have hd : (0 : ℝ) < (215671155821681003462656)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_right_second_lower (t : ℝ) : ℝ :=
    99756237411072088691699171 + 83165197693134169673280*t + 21869736837965947392*t^2 + 490691831021568*t^3 + 2878537728*t^4

theorem fixed22_right_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 22 (17/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (215671155821681003462656)*(1) * (second_lower 22 (17/16) ((1/4:ℝ)*t)) = certificate_fixed22_right_second_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_right_second_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_right_second_lower t := by
    unfold certificate_fixed22_right_second_lower
    positivity
  have hd : (0 : ℝ) < (215671155821681003462656)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_right_reject_second_larger (t : ℝ) : ℝ :=
    1 + 438175836845658858279282830052502*(1-t)^5 + 2195131633998188999493711377241470*t*(1-t)^4 + 4398768312461523045361207982992924*t^2*(1-t)^3 + 4407273501852496862738657348691772*t^3*(1-t)^2 + 2207889418084886274046495013985070*t^4*(1-t) + 442428431541382315454448226883878*t^5

theorem fixed22_right_reject_second_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_larger 22 (17/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (36743463475028149197925777408)*(1) * (reject_second_larger 22 (17/16) ((1/4:ℝ)*t)) = certificate_fixed22_right_reject_second_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_right_reject_second_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_right_reject_second_larger t := by
    unfold certificate_fixed22_right_reject_second_larger
    positivity
  have hd : (0 : ℝ) < (36743463475028149197925777408)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed22_right_reject_second_vertical (t : ℝ) : ℝ :=
    3761030557024598617571 + 80769386867838270803520*t + 21855351456973726208*t^2 + 490691831021568*t^3 + 2878537728*t^4

theorem fixed22_right_reject_second_vertical {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_vertical 22 (17/16) ((1/4:ℝ)*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (215671155821681003462656)*(1) * (reject_second_vertical 22 (17/16) ((1/4:ℝ)*t)) = certificate_fixed22_right_reject_second_vertical t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed22_right_reject_second_vertical]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed22_right_reject_second_vertical t := by
    unfold certificate_fixed22_right_reject_second_vertical
    positivity
  have hd : (0 : ℝ) < (215671155821681003462656)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.BoundedUniformGuards
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_left_first_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_left_first_upper
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_left_reject_first_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_left_second_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_left_reject_second_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_left_third_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_left_reject_third
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_top_first_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_top_first_upper
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_top_reject_first_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_top_second_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_top_reject_second_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_top_third_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_top_reject_third
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_right_first_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_right_first_upper
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_right_reject_first_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_right_second_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_right_reject_second_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed22_right_reject_second_vertical
