import ArithmeticTopology.BoundedUniformRational

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.BoundedUniformGuards
open BoundedUniformModel

private def certificate_fixed23_left_first_lower (t : ℝ) : ℝ :=
    115288240002416297763 + 470973415352122496*t + 71031496785920*t^2 + 2791309312*t^3

theorem fixed23_left_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 23 ((1*t)-(7/8:ℝ)+1/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (236080681643278336)*(1) * (first_lower 23 ((1*t)-(7/8:ℝ)+1/16) (1*t)) = certificate_fixed23_left_first_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_left_first_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_left_first_lower t := by
    unfold certificate_fixed23_left_first_lower
    positivity
  have hd : (0 : ℝ) < (236080681643278336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_left_first_upper (t : ℝ) : ℝ :=
    1 + 113188378849139167324*(1-t)^3 + 339171015432102311060*t*(1-t)^2 + 338776826372732188692*t^2*(1-t) + 112794189786977735644*t^3

theorem fixed23_left_first_upper {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_upper 23 ((1*t)-(7/8:ℝ)+1/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (236080681643278336)*(1) * (first_upper 23 ((1*t)-(7/8:ℝ)+1/16) (1*t)) = certificate_fixed23_left_first_upper t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_left_first_upper]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_left_first_upper t := by
    unfold certificate_fixed23_left_first_upper
    positivity
  have hd : (0 : ℝ) < (236080681643278336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_left_reject_first_larger (t : ℝ) : ℝ :=
    1 + 4096305425000061213878328236*(1-t)^4 + 16378173820044881277286553776*t*(1-t)^3 + 24556685868108947270655157256*t^2*(1-t)^2 + 16364071975740057508909116592*t^3*(1-t) + 4089254502675918511171650988*t^4

theorem fixed23_left_reject_first_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_first_larger 23 ((1*t)-(7/8:ℝ)+1/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (367666387654882241806336)*(1) * (reject_first_larger 23 ((1*t)-(7/8:ℝ)+1/16) (1*t)) = certificate_fixed23_left_reject_first_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_left_reject_first_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_left_reject_first_larger t := by
    unfold certificate_fixed23_left_reject_first_larger
    positivity
  have hd : (0 : ℝ) < (367666387654882241806336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_left_second_lower (t : ℝ) : ℝ :=
    171432679164205535362027219 + 8469568232899324435830272*t + 3180295847728245407744*t^2 + 347785174185934848*t^3 + 11790490533888*t^4

theorem fixed23_left_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 23 ((1*t)-(7/8:ℝ)+1/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (367666387654882241806336)*(1) * (second_lower 23 ((1*t)-(7/8:ℝ)+1/16) (1*t)) = certificate_fixed23_left_second_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_left_second_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_left_second_lower t := by
    unfold certificate_fixed23_left_second_lower
    positivity
  have hd : (0 : ℝ) < (367666387654882241806336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_left_reject_second_larger (t : ℝ) : ℝ :=
    1 + 1047549099500007037516817360854420*(1-t)^5 + 5238073248421740331860738259812452*t*(1-t)^4 + 10476796356956937111112560826669512*t^2*(1-t)^3 + 10477440573572572386504878102753992*t^3*(1-t)^2 + 5239039572461085210296210738202084*t^4*(1-t) + 1047871206923716635026302339254804*t^5

theorem fixed23_left_reject_second_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_larger 23 ((1*t)-(7/8:ℝ)+1/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (71574351017551235776923041792)*(1) * (reject_second_larger 23 ((1*t)-(7/8:ℝ)+1/16) (1*t)) = certificate_fixed23_left_reject_second_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_left_reject_second_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_left_reject_second_larger t := by
    unfold certificate_fixed23_left_reject_second_larger
    positivity
  have hd : (0 : ℝ) < (71574351017551235776923041792)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_left_third_lower (t : ℝ) : ℝ :=
    1 + 751963176818527596721572608618*(1-t)^5 + 3743777695121069849368164497298*t*(1-t)^4 + 7461149063715569711174251025956*t^2*(1-t)^3 + 7440414557319159021892558961956*t^3*(1-t)^2 + 3712676820057619558856382067218*t^4*(1-t) + 741596808151493529161706147306*t^5

theorem fixed23_left_third_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_lower 23 (7/8:ℝ) ((1*t)-(7/8:ℝ)+1/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (71574351017551235776923041792)*(1) * (third_lower 23 (7/8:ℝ) ((1*t)-(7/8:ℝ)+1/16) (1*t)) = certificate_fixed23_left_third_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_left_third_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_left_third_lower t := by
    unfold certificate_fixed23_left_third_lower
    positivity
  have hd : (0 : ℝ) < (71574351017551235776923041792)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_left_reject_third (t : ℝ) : ℝ :=
    1 + 13498137109839988777466346403695719506*(1-t)^6 + 2915718986802219914979525076007421149932*t*(1-t)^5 + 14377015340161705586359080793531325840846*t^2*(1-t)^4 + 28620834292876370070736658750994694336616*t^3*(1-t)^3 + 28555128649025367659077549504836496075470*t^4*(1-t)^2 + 14258209668716386642799963205935095424748*t^5*(1-t) + 2849120822098063394263093349789403708754*t^6

theorem fixed23_left_reject_third {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_third 23 (7/8:ℝ) ((1*t)-(7/8:ℝ)+1/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (222936352980619746738642598267715584)*(1) * (reject_third 23 (7/8:ℝ) ((1*t)-(7/8:ℝ)+1/16) (1*t)) = certificate_fixed23_left_reject_third t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_left_reject_third]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_left_reject_third t := by
    unfold certificate_fixed23_left_reject_third
    positivity
  have hd : (0 : ℝ) < (222936352980619746738642598267715584)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_top_first_lower (t : ℝ) : ℝ :=
    115759284452056515491 + 196744251556205892*t + 12389435096976*t^2 + 203297472*t^3

theorem fixed23_top_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 23 (3/16+14/16*t) 1 := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (236080681643278336)*(1) * (first_lower 23 (3/16+14/16*t) 1) = certificate_fixed23_top_first_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_top_first_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_top_first_lower t := by
    unfold certificate_fixed23_top_first_lower
    positivity
  have hd : (0 : ℝ) < (236080681643278336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_top_first_upper (t : ℝ) : ℝ :=
    1 + 112794189786977735644*(1-t)^3 + 338217922256573973072*t*(1-t)^2 + 338053263301233049980*t^2*(1-t) + 112629530831433515080*t^3

theorem fixed23_top_first_upper {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_upper 23 (3/16+14/16*t) 1 := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (236080681643278336)*(1) * (first_upper 23 (3/16+14/16*t) 1) = certificate_fixed23_top_first_upper t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_top_first_upper]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_top_first_upper t := by
    unfold certificate_fixed23_top_first_upper
    positivity
  have hd : (0 : ℝ) < (236080681643278336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_top_reject_first_larger (t : ℝ) : ℝ :=
    1 + 4089254502675918511171650988*(1-t)^4 + 16350690712377449759670814720*t*(1-t)^3 + 24516544363458019118613961944*t^2*(1-t)^2 + 16338034600458539662157749600*t^3*(1-t) + 4082926446702051433426210780*t^4

theorem fixed23_top_reject_first_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_first_larger 23 (3/16+14/16*t) 1 := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (367666387654882241806336)*(1) * (reject_first_larger 23 (3/16+14/16*t) 1) = certificate_fixed23_top_reject_first_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_top_reject_first_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_top_reject_first_larger t := by
    unfold certificate_fixed23_top_reject_first_larger
    positivity
  have hd : (0 : ℝ) < (367666387654882241806336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_top_second_lower (t : ℝ) : ℝ :=
    179905428040749552719733971 + 6921130230335813936069808*t + 781735630849404309792*t^2 + 29139951348087552*t^3 + 358616740608*t^4

theorem fixed23_top_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 23 (3/16+14/16*t) 1 := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (367666387654882241806336)*(1) * (second_lower 23 (3/16+14/16*t) 1) = certificate_fixed23_top_second_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_top_second_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_top_second_lower t := by
    unfold certificate_fixed23_top_second_lower
    positivity
  have hd : (0 : ℝ) < (367666387654882241806336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_top_reject_second_larger (t : ℝ) : ℝ :=
    1 + 1047871206923716635026302339254804*(1-t)^5 + 5207874584088384535678321425127080*t*(1-t)^4 + 10352781172598025576660021208904952*t^2*(1-t)^3 + 10289808082203118757605623244049472*t^3*(1-t)^2 + 5113414948347108210162967402244820*t^4*(1-t) + 1016384661577347128495057400068856*t^5

theorem fixed23_top_reject_second_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_larger 23 (3/16+14/16*t) 1 := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (71574351017551235776923041792)*(1) * (reject_second_larger 23 (3/16+14/16*t) 1) = certificate_fixed23_top_reject_second_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_top_reject_second_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_top_reject_second_larger t := by
    unfold certificate_fixed23_top_reject_second_larger
    positivity
  have hd : (0 : ℝ) < (71574351017551235776923041792)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_top_third_lower (t : ℝ) : ℝ :=
    741596808151493529161706147307 + 31611649673934657917881199246268*t + 5099458084631543450286751968*t^2 + 297878743786989120352128*t^3 + 7542649989463373568*t^4 + 70288881159168*t^5

theorem fixed23_top_third_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < third_lower 23 (7/8:ℝ) (3/16+14/16*t) 1 := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (71574351017551235776923041792)*(1) * (third_lower 23 (7/8:ℝ) (3/16+14/16*t) 1) = certificate_fixed23_top_third_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_top_third_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_top_third_lower t := by
    unfold certificate_fixed23_top_third_lower
    positivity
  have hd : (0 : ℝ) < (71574351017551235776923041792)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_top_reject_third (t : ℝ) : ℝ :=
    1 + 2849120822098063394263093349789403708754*(1-t)^6 + 14780980825878915289499940763099127318004*t*(1-t)^5 + 31167606960214823148790477112739040883910*t^2*(1-t)^4 + 33843035985399842906092979455330854119672*t^3*(1-t)^3 + 19596462122227303718901808857017955655422*t^4*(1-t)^2 + 5524064932308175204786647212111760912468*t^5*(1-t) + 534891839046743138423981461684734148138*t^6

theorem fixed23_top_reject_third {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_third 23 (7/8:ℝ) (3/16+14/16*t) 1 := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (222936352980619746738642598267715584)*(1) * (reject_third 23 (7/8:ℝ) (3/16+14/16*t) 1) = certificate_fixed23_top_reject_third t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_top_reject_third]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_top_reject_third t := by
    unfold certificate_fixed23_top_reject_third
    positivity
  have hd : (0 : ℝ) < (222936352980619746738642598267715584)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_right_first_lower (t : ℝ) : ℝ :=
    115709764575007711383 + 246257106880886432*t + 19410963829760*t^2 + 398688256*t^3

theorem fixed23_right_first_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_lower 23 (17/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (236080681643278336)*(1) * (first_lower 23 (17/16) (1*t)) = certificate_fixed23_right_first_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_right_first_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_right_first_lower t := by
    unfold certificate_fixed23_right_first_lower
    positivity
  have hd : (0 : ℝ) < (236080681643278336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_right_first_upper (t : ℝ) : ℝ :=
    1 + 112835630824355031784*(1-t)^3 + 338300811047881746968*t*(1-t)^2 + 338094711055358918520*t^2*(1-t) + 112629530831433515080*t^3

theorem fixed23_right_first_upper {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < first_upper 23 (17/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (236080681643278336)*(1) * (first_upper 23 (17/16) (1*t)) = certificate_fixed23_right_first_upper t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_right_first_upper]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_right_first_upper t := by
    unfold certificate_fixed23_right_first_upper
    positivity
  have hd : (0 : ℝ) < (236080681643278336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_right_reject_first_larger (t : ℝ) : ℝ :=
    1 + 4082750060060420644024045916*(1-t)^4 + 16331177133814564476713470960*t*(1-t)^3 + 24497030534192163432086467496*t^2*(1-t)^2 + 16331529907140071913126922480*t^3*(1-t) + 4082926446702051433426210780*t^4

theorem fixed23_right_reject_first_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_first_larger 23 (17/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (367666387654882241806336)*(1) * (reject_first_larger 23 (17/16) (1*t)) = certificate_fixed23_right_reject_first_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_right_reject_first_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_right_reject_first_larger t := by
    unfold certificate_fixed23_right_reject_first_larger
    positivity
  have hd : (0 : ℝ) < (367666387654882241806336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_right_second_lower (t : ℝ) : ℝ :=
    186260404289888198760099619 + 566391029345290607126912*t + 544673757151830886400*t^2 + 42865004523159552*t^3 + 880303669248*t^4

theorem fixed23_right_second_lower {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < second_lower 23 (17/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (367666387654882241806336)*(1) * (second_lower 23 (17/16) (1*t)) = certificate_fixed23_right_second_lower t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_right_second_lower]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_right_second_lower t := by
    unfold certificate_fixed23_right_second_lower
    positivity
  have hd : (0 : ℝ) < (367666387654882241806336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_right_reject_second_larger (t : ℝ) : ℝ :=
    1 + 980096647801132864520754510550360*(1-t)^5 + 4936766917342369176522096701925464*t*(1-t)^4 + 9946105526747652452092187572188144*t^2*(1-t)^3 + 10018681554250083965565905087921968*t^3*(1-t)^2 + 5045630958621014954186084940699960*t^4*(1-t) + 1016384661577347128495057400068856*t^5

theorem fixed23_right_reject_second_larger {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_larger 23 (17/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (71574351017551235776923041792)*(1) * (reject_second_larger 23 (17/16) (1*t)) = certificate_fixed23_right_reject_second_larger t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_right_reject_second_larger]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_right_reject_second_larger t := by
    unfold certificate_fixed23_right_reject_second_larger
    positivity
  have hd : (0 : ℝ) < (71574351017551235776923041792)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

private def certificate_fixed23_right_reject_second_vertical (t : ℝ) : ℝ :=
    29866328802357926321955 + 550748868730444353366400*t + 544345297073022846976*t^2 + 42865004523159552*t^3 + 880303669248*t^4

theorem fixed23_right_reject_second_vertical {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < reject_second_vertical 23 (17/16) (1*t) := by
  have htc : 0 ≤ 1-t := by linarith
  have hid : (367666387654882241806336)*(1) * (reject_second_vertical 23 (17/16) (1*t)) = certificate_fixed23_right_reject_second_vertical t := by
    dsimp only [R, H, b2, b3, V1, S1, V2, S2, V3, S3, N, first_lower, first_upper, reject_first_larger, second_lower, reject_second_larger, third_lower, reject_third, reject_second_vertical, lens, V_upper, V_lower, S_upper, S_lower, certificate_fixed23_right_reject_second_vertical]
    unfold X
    field_simp
    ring
  have hp : 0 < certificate_fixed23_right_reject_second_vertical t := by
    unfold certificate_fixed23_right_reject_second_vertical
    positivity
  have hd : (0 : ℝ) < (367666387654882241806336)*(1) := by positivity
  exact (mul_pos_iff_of_pos_left hd).mp (hid.symm ▸ hp)

end ArithmeticTopology.BoundedUniformGuards
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_left_first_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_left_first_upper
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_left_reject_first_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_left_second_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_left_reject_second_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_left_third_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_left_reject_third
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_top_first_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_top_first_upper
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_top_reject_first_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_top_second_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_top_reject_second_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_top_third_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_top_reject_third
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_right_first_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_right_first_upper
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_right_reject_first_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_right_second_lower
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_right_reject_second_larger
#print axioms ArithmeticTopology.BoundedUniformGuards.fixed23_right_reject_second_vertical
