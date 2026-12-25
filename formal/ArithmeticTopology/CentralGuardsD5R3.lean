import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d5_r3_start_0 (q:ℝ):ℝ := 492607878191 + 222003633488*(q-19) + 43698022384*(q-19)^2 + 4907478960*(q-19)^3 + 343974147*(q-19)^4 + 15410360*(q-19)^5 + 430984*(q-19)^6 + 6880*(q-19)^7 + 48*(q-19)^8
private def d_d5_r3_start_0 (q:ℝ):ℝ := 17585462569032 + 8481434965924*(q-19) + 1817961644352*(q-19)^2 + 227299927064*(q-19)^3 + 18268832952*(q-19)^4 + 978844164*(q-19)^5 + 34962912*(q-19)^6 + 802784*(q-19)^7 + 10752*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_start_0 {q:ℝ} (hq:19≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)))=n_d5_r3_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_start_0,n_d5_r3_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_start_0 q := by unfold n_d5_r3_start_0; positivity
  have hd:0<d_d5_r3_start_0 q := by unfold d_d5_r3_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_start_1 (q:ℝ):ℝ := 171024077771 + 76639726978*(q-19) + 15003384606*(q-19)^2 + 1676098982*(q-19)^3 + 116882273*(q-19)^4 + 5210456*(q-19)^5 + 145016*(q-19)^6 + 2304*(q-19)^7 + 16*(q-19)^8
private def d_d5_r3_start_1 (q:ℝ):ℝ := 925550661528 + 397678121284*(q-19) + 74751764372*(q-19)^2 + 8028850668*(q-19)^3 + 538946436*(q-19)^4 + 23152512*(q-19)^5 + 621600*(q-19)^6 + 9536*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_start_1 {q:ℝ} (hq:19≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)))=n_d5_r3_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_start_1,n_d5_r3_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_start_1 q := by unfold n_d5_r3_start_1; positivity
  have hd:0<d_d5_r3_start_1 q := by unfold d_d5_r3_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_finish_0 (q:ℝ):ℝ := 18138458175025 + 7942442979886*(q-19) + 1521339666878*(q-19)^2 + 166495805458*(q-19)^3 + 11386906875*(q-19)^4 + 498351048*(q-19)^5 + 13629928*(q-19)^6 + 212992*(q-19)^7 + 1456*(q-19)^8
private def d_d5_r3_finish_0 (q:ℝ):ℝ := 12032158599864 + 5169815576692*(q-19) + 971772936836*(q-19)^2 + 104375058684*(q-19)^3 + 7006303668*(q-19)^4 + 300982656*(q-19)^5 + 8080800*(q-19)^6 + 123968*(q-19)^7 + 832*(q-19)^8
theorem d5_r3_finish_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c8 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_finish_0 q*(upperV q (r3c8 q 5))=n_d5_r3_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_finish_0,n_d5_r3_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_finish_0 q := by unfold n_d5_r3_finish_0; positivity
  have hd:0<d_d5_r3_finish_0 q := by unfold d_d5_r3_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_finish_1 (q:ℝ):ℝ := 874446534625 + 333697760504*(q-19) + 54567825219*(q-19)^2 + 4956680358*(q-19)^3 + 270110984*(q-19)^4 + 8830640*(q-19)^5 + 160368*(q-19)^6 + 1248*(q-19)^7
private def d_d5_r3_finish_1 (q:ℝ):ℝ := 633271505256 + 238765477444*(q-19) + 38579339968*(q-19)^2 + 3462932564*(q-19)^3 + 186493216*(q-19)^4 + 6025760*(q-19)^5 + 108160*(q-19)^6 + 832*(q-19)^7
theorem d5_r3_finish_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c8 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_finish_1 q*(upperS q (r3c8 q 5))=n_d5_r3_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_finish_1,n_d5_r3_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_finish_1 q := by unfold n_d5_r3_finish_1; positivity
  have hd:0<d_d5_r3_finish_1 q := by unfold d_d5_r3_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_first_0_0 (q:ℝ):ℝ := 9642913116 + 3768257986*(q-19) + 630446436*(q-19)^2 + 58544961*(q-19)^3 + 3259336*(q-19)^4 + 108792*(q-19)^5 + 2016*(q-19)^6 + 16*(q-19)^7
private def d_d5_r3_first_0_0 (q:ℝ):ℝ := 244242535681 + 104228678100*(q-19) + 19458985166*(q-19)^2 + 2075888700*(q-19)^3 + 138406641*(q-19)^4 + 5905800*(q-19)^5 + 157496*(q-19)^6 + 2400*(q-19)^7 + 16*(q-19)^8
theorem d5_r3_first_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r3_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_first_0_0,n_d5_r3_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_first_0_0 q := by unfold n_d5_r3_first_0_0; positivity
  have hd:0<d_d5_r3_first_0_0 q := by unfold d_d5_r3_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_first_0_1 (q:ℝ):ℝ := 1554346215239 + 671528415300*(q-19) + 126910094996*(q-19)^2 + 13703383528*(q-19)^3 + 924650727*(q-19)^4 + 39925080*(q-19)^5 + 1077288*(q-19)^6 + 16608*(q-19)^7 + 112*(q-19)^8
private def d_d5_r3_first_0_1 (q:ℝ):ℝ := 976970142724 + 416914712400*(q-19) + 77835940664*(q-19)^2 + 8303554800*(q-19)^3 + 553626564*(q-19)^4 + 23623200*(q-19)^5 + 629984*(q-19)^6 + 9600*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_first_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r3_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_first_0_1,n_d5_r3_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_first_0_1 q := by unfold n_d5_r3_first_0_1; positivity
  have hd:0<d_d5_r3_first_0_1 q := by unfold d_d5_r3_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_first_1_0 (q:ℝ):ℝ := 143016770833 + 66262953744*(q-19) + 13356895048*(q-19)^2 + 1531080164*(q-19)^3 + 109225505*(q-19)^4 + 4968136*(q-19)^5 + 140760*(q-19)^6 + 2272*(q-19)^7 + 16*(q-19)^8
private def d_d5_r3_first_1_0 (q:ℝ):ℝ := 976970142724 + 416914712400*(q-19) + 77835940664*(q-19)^2 + 8303554800*(q-19)^3 + 553626564*(q-19)^4 + 23623200*(q-19)^5 + 629984*(q-19)^6 + 9600*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_first_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r3_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_first_1_0,n_d5_r3_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_first_1_0 q := by unfold n_d5_r3_first_1_0; positivity
  have hd:0<d_d5_r3_first_1_0 q := by unfold d_d5_r3_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_first_1_1 (q:ℝ):ℝ := 21826201758 + 8360704343*(q-19) + 1372399828*(q-19)^2 + 125140586*(q-19)^3 + 6845744*(q-19)^4 + 224672*(q-19)^5 + 4096*(q-19)^6 + 32*(q-19)^7
private def d_d5_r3_first_1_1 (q:ℝ):ℝ := 12854870299 + 4809147779*(q-19) + 771044073*(q-19)^2 + 68676033*(q-19)^3 + 3670032*(q-19)^4 + 117672*(q-19)^5 + 2096*(q-19)^6 + 16*(q-19)^7
theorem d5_r3_first_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r3_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_first_1_1,n_d5_r3_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_first_1_1 q := by unfold n_d5_r3_first_1_1; positivity
  have hd:0<d_d5_r3_first_1_1 q := by unfold d_d5_r3_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_last_0_0 (q:ℝ):ℝ := 9642913116 + 3768257986*(q-19) + 630446436*(q-19)^2 + 58544961*(q-19)^3 + 3259336*(q-19)^4 + 108792*(q-19)^5 + 2016*(q-19)^6 + 16*(q-19)^7
private def d_d5_r3_last_0_0 (q:ℝ):ℝ := 244242535681 + 104228678100*(q-19) + 19458985166*(q-19)^2 + 2075888700*(q-19)^3 + 138406641*(q-19)^4 + 5905800*(q-19)^5 + 157496*(q-19)^6 + 2400*(q-19)^7 + 16*(q-19)^8
theorem d5_r3_last_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r3c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_last_0_0 q*(upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r3c0 q 5))=n_d5_r3_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_last_0_0,n_d5_r3_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_last_0_0 q := by unfold n_d5_r3_last_0_0; positivity
  have hd:0<d_d5_r3_last_0_0 q := by unfold d_d5_r3_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_last_0_1 (q:ℝ):ℝ := 1651772600663 + 720439863854*(q-19) + 137437021865*(q-19)^2 + 14978052768*(q-19)^3 + 1019936848*(q-19)^4 + 44438528*(q-19)^5 + 1209808*(q-19)^6 + 18816*(q-19)^7 + 128*(q-19)^8
private def d_d5_r3_last_0_1 (q:ℝ):ℝ := 976970142724 + 416914712400*(q-19) + 77835940664*(q-19)^2 + 8303554800*(q-19)^3 + 553626564*(q-19)^4 + 23623200*(q-19)^5 + 629984*(q-19)^6 + 9600*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_last_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r3c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_last_0_1 q*(upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r3c0 q 5))=n_d5_r3_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_last_0_1,n_d5_r3_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_last_0_1 q := by unfold n_d5_r3_last_0_1; positivity
  have hd:0<d_d5_r3_last_0_1 q := by unfold d_d5_r3_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_last_1_0 (q:ℝ):ℝ := 45590385409 + 17351505190*(q-19) + 2829968179*(q-19)^2 + 256410924*(q-19)^3 + 13939384*(q-19)^4 + 454688*(q-19)^5 + 8240*(q-19)^6 + 64*(q-19)^7
private def d_d5_r3_last_1_0 (q:ℝ):ℝ := 976970142724 + 416914712400*(q-19) + 77835940664*(q-19)^2 + 8303554800*(q-19)^3 + 553626564*(q-19)^4 + 23623200*(q-19)^5 + 629984*(q-19)^6 + 9600*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_last_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r3c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_last_1_0 q*(upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r3c0 q 5))=n_d5_r3_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_last_1_0,n_d5_r3_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_last_1_0 q := by unfold n_d5_r3_last_1_0; positivity
  have hd:0<d_d5_r3_last_1_0 q := by unfold d_d5_r3_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_last_1_1 (q:ℝ):ℝ := 21826201758 + 8360704343*(q-19) + 1372399828*(q-19)^2 + 125140586*(q-19)^3 + 6845744*(q-19)^4 + 224672*(q-19)^5 + 4096*(q-19)^6 + 32*(q-19)^7
private def d_d5_r3_last_1_1 (q:ℝ):ℝ := 12854870299 + 4809147779*(q-19) + 771044073*(q-19)^2 + 68676033*(q-19)^3 + 3670032*(q-19)^4 + 117672*(q-19)^5 + 2096*(q-19)^6 + 16*(q-19)^7
theorem d5_r3_last_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r3c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_last_1_1 q*(upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r3c0 q 5))=n_d5_r3_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_last_1_1,n_d5_r3_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_last_1_1 q := by unfold n_d5_r3_last_1_1; positivity
  have hd:0<d_d5_r3_last_1_1 q := by unfold d_d5_r3_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link0_0_0 (q:ℝ):ℝ := 57389408323 + 21862192571*(q-19) + 3565399715*(q-19)^2 + 322775381*(q-19)^3 + 17522720*(q-19)^4 + 570568*(q-19)^5 + 10320*(q-19)^6 + 80*(q-19)^7
private def d_d5_r3_link0_0_0 (q:ℝ):ℝ := 18562432711756 + 8898349678324*(q-19) + 1895797585016*(q-19)^2 + 235603481864*(q-19)^3 + 18822459516*(q-19)^4 + 1002467364*(q-19)^5 + 35592896*(q-19)^6 + 812384*(q-19)^7 + 10816*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_link0_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c0 q 5) - lowerV q (r3c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link0_0_0 q*(upperV q (r3c0 q 5) - lowerV q (r3c1 q 5))=n_d5_r3_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link0_0_0,n_d5_r3_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link0_0_0 q := by unfold n_d5_r3_link0_0_0; positivity
  have hd:0<d_d5_r3_link0_0_0 q := by unfold d_d5_r3_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link0_0_1 (q:ℝ):ℝ := 15816879042816 + 7717355534172*(q-19) + 1673536741148*(q-19)^2 + 211700223863*(q-19)^3 + 17215716328*(q-19)^4 + 933343212*(q-19)^5 + 33734208*(q-19)^6 + 783824*(q-19)^7 + 10624*(q-19)^8 + 64*(q-19)^9
private def d_d5_r3_link0_0_1 (q:ℝ):ℝ := 9281216355878 + 4449174839162*(q-19) + 947898792508*(q-19)^2 + 117801740932*(q-19)^3 + 9411229758*(q-19)^4 + 501233682*(q-19)^5 + 17796448*(q-19)^6 + 406192*(q-19)^7 + 5408*(q-19)^8 + 32*(q-19)^9
theorem d5_r3_link0_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c0 q 5) - lowerV q (r3c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link0_0_1 q*(upperS q (r3c0 q 5) - lowerV q (r3c1 q 5))=n_d5_r3_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link0_0_1,n_d5_r3_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link0_0_1 q := by unfold n_d5_r3_link0_0_1; positivity
  have hd:0<d_d5_r3_link0_0_1 q := by unfold d_d5_r3_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link0_1_0 (q:ℝ):ℝ := 2015432617 + 650038010*(q-19) + 87247803*(q-19)^2 + 6239624*(q-19)^3 + 250840*(q-19)^4 + 5376*(q-19)^5 + 48*(q-19)^6
private def d_d5_r3_link0_1_0 (q:ℝ):ℝ := 488485071362 + 208457356200*(q-19) + 38917970332*(q-19)^2 + 4151777400*(q-19)^3 + 276813282*(q-19)^4 + 11811600*(q-19)^5 + 314992*(q-19)^6 + 4800*(q-19)^7 + 32*(q-19)^8
theorem d5_r3_link0_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c0 q 5) - lowerS q (r3c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link0_1_0 q*(upperV q (r3c0 q 5) - lowerS q (r3c1 q 5))=n_d5_r3_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link0_1_0,n_d5_r3_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link0_1_0 q := by unfold n_d5_r3_link0_1_0; positivity
  have hd:0<d_d5_r3_link0_1_0 q := by unfold d_d5_r3_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link0_1_1 (q:ℝ):ℝ := 1665945006145 + 725033483118*(q-19) + 138057373263*(q-19)^2 + 15022731600*(q-19)^3 + 1021746816*(q-19)^4 + 44477632*(q-19)^5 + 1210160*(q-19)^6 + 18816*(q-19)^7 + 128*(q-19)^8
private def d_d5_r3_link0_1_1 (q:ℝ):ℝ := 976970142724 + 416914712400*(q-19) + 77835940664*(q-19)^2 + 8303554800*(q-19)^3 + 553626564*(q-19)^4 + 23623200*(q-19)^5 + 629984*(q-19)^6 + 9600*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_link0_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c0 q 5) - lowerS q (r3c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link0_1_1 q*(upperS q (r3c0 q 5) - lowerS q (r3c1 q 5))=n_d5_r3_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link0_1_1,n_d5_r3_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link0_1_1 q := by unfold n_d5_r3_link0_1_1; positivity
  have hd:0<d_d5_r3_link0_1_1 q := by unfold d_d5_r3_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link1_0_0 (q:ℝ):ℝ := 9548094300 + 3748018882*(q-19) + 628826724*(q-19)^2 + 58487361*(q-19)^3 + 3258568*(q-19)^4 + 108792*(q-19)^5 + 2016*(q-19)^6 + 16*(q-19)^7
private def d_d5_r3_link1_0_0 (q:ℝ):ℝ := 4640608177939 + 2224587419581*(q-19) + 473949396254*(q-19)^2 + 58900870466*(q-19)^3 + 4705614879*(q-19)^4 + 250616841*(q-19)^5 + 8898224*(q-19)^6 + 203096*(q-19)^7 + 2704*(q-19)^8 + 16*(q-19)^9
theorem d5_r3_link1_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c1 q 5) - lowerV q (r3c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link1_0_0 q*(upperV q (r3c1 q 5) - lowerV q (r3c2 q 5))=n_d5_r3_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link1_0_0,n_d5_r3_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link1_0_0 q := by unfold n_d5_r3_link1_0_0; positivity
  have hd:0<d_d5_r3_link1_0_0 q := by unfold d_d5_r3_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link1_0_1 (q:ℝ):ℝ := 1687928219933 + 734133838829*(q-19) + 139656274169*(q-19)^2 + 15177606939*(q-19)^3 + 1030693000*(q-19)^4 + 44786168*(q-19)^5 + 1216048*(q-19)^6 + 18864*(q-19)^7 + 128*(q-19)^8
private def d_d5_r3_link1_0_1 (q:ℝ):ℝ := 18562432711756 + 8898349678324*(q-19) + 1895797585016*(q-19)^2 + 235603481864*(q-19)^3 + 18822459516*(q-19)^4 + 1002467364*(q-19)^5 + 35592896*(q-19)^6 + 812384*(q-19)^7 + 10816*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_link1_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c1 q 5) - lowerV q (r3c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link1_0_1 q*(upperS q (r3c1 q 5) - lowerV q (r3c2 q 5))=n_d5_r3_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link1_0_1,n_d5_r3_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link1_0_1 q := by unfold n_d5_r3_link1_0_1; positivity
  have hd:0<d_d5_r3_link1_0_1 q := by unfold d_d5_r3_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link1_1_0 (q:ℝ):ℝ := 8676215611 + 3495617383*(q-19) + 597758179*(q-19)^2 + 56395953*(q-19)^3 + 3177088*(q-19)^4 + 107048*(q-19)^5 + 2000*(q-19)^6 + 16*(q-19)^7
private def d_d5_r3_link1_1_0 (q:ℝ):ℝ := 18562432711756 + 8898349678324*(q-19) + 1895797585016*(q-19)^2 + 235603481864*(q-19)^3 + 18822459516*(q-19)^4 + 1002467364*(q-19)^5 + 35592896*(q-19)^6 + 812384*(q-19)^7 + 10816*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_link1_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c1 q 5) - lowerS q (r3c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link1_1_0 q*(upperV q (r3c1 q 5) - lowerS q (r3c2 q 5))=n_d5_r3_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link1_1_0,n_d5_r3_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link1_1_0 q := by unfold n_d5_r3_link1_1_0; positivity
  have hd:0<d_d5_r3_link1_1_0 q := by unfold d_d5_r3_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link1_1_1 (q:ℝ):ℝ := 21821211294 + 8359901783*(q-19) + 1372356820*(q-19)^2 + 125139818*(q-19)^3 + 6845744*(q-19)^4 + 224672*(q-19)^5 + 4096*(q-19)^6 + 32*(q-19)^7
private def d_d5_r3_link1_1_1 (q:ℝ):ℝ := 244242535681 + 104228678100*(q-19) + 19458985166*(q-19)^2 + 2075888700*(q-19)^3 + 138406641*(q-19)^4 + 5905800*(q-19)^5 + 157496*(q-19)^6 + 2400*(q-19)^7 + 16*(q-19)^8
theorem d5_r3_link1_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c1 q 5) - lowerS q (r3c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link1_1_1 q*(upperS q (r3c1 q 5) - lowerS q (r3c2 q 5))=n_d5_r3_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link1_1_1,n_d5_r3_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link1_1_1 q := by unfold n_d5_r3_link1_1_1; positivity
  have hd:0<d_d5_r3_link1_1_1 q := by unfold d_d5_r3_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link2_0_0 (q:ℝ):ℝ := 811090751117 + 354822292733*(q-19) + 67872151333*(q-19)^2 + 7415135699*(q-19)^3 + 506092196*(q-19)^4 + 22097176*(q-19)^5 + 602768*(q-19)^6 + 9392*(q-19)^7 + 64*(q-19)^8
private def d_d5_r3_link2_0_0 (q:ℝ):ℝ := 18562432711756 + 8898349678324*(q-19) + 1895797585016*(q-19)^2 + 235603481864*(q-19)^3 + 18822459516*(q-19)^4 + 1002467364*(q-19)^5 + 35592896*(q-19)^6 + 812384*(q-19)^7 + 10816*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_link2_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c2 q 5) - lowerV q (r3c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link2_0_0 q*(upperV q (r3c2 q 5) - lowerV q (r3c3 q 5))=n_d5_r3_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link2_0_0,n_d5_r3_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link2_0_0 q := by unfold n_d5_r3_link2_0_0; positivity
  have hd:0<d_d5_r3_link2_0_0 q := by unfold d_d5_r3_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link2_0_1 (q:ℝ):ℝ := 66040520699 + 25269726048*(q-19) + 4143192317*(q-19)^2 + 377336526*(q-19)^3 + 20616408*(q-19)^4 + 675760*(q-19)^5 + 12304*(q-19)^6 + 96*(q-19)^7
private def d_d5_r3_link2_0_1 (q:ℝ):ℝ := 488485071362 + 208457356200*(q-19) + 38917970332*(q-19)^2 + 4151777400*(q-19)^3 + 276813282*(q-19)^4 + 11811600*(q-19)^5 + 314992*(q-19)^6 + 4800*(q-19)^7 + 32*(q-19)^8
theorem d5_r3_link2_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c2 q 5) - lowerV q (r3c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link2_0_1 q*(upperS q (r3c2 q 5) - lowerV q (r3c3 q 5))=n_d5_r3_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link2_0_1,n_d5_r3_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link2_0_1 q := by unfold n_d5_r3_link2_0_1; positivity
  have hd:0<d_d5_r3_link2_0_1 q := by unfold d_d5_r3_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link2_1_0 (q:ℝ):ℝ := 9448007772 + 3726948034*(q-19) + 627163236*(q-19)^2 + 58428993*(q-19)^3 + 3257800*(q-19)^4 + 108792*(q-19)^5 + 2016*(q-19)^6 + 16*(q-19)^7
private def d_d5_r3_link2_1_0 (q:ℝ):ℝ := 9281216355878 + 4449174839162*(q-19) + 947898792508*(q-19)^2 + 117801740932*(q-19)^3 + 9411229758*(q-19)^4 + 501233682*(q-19)^5 + 17796448*(q-19)^6 + 406192*(q-19)^7 + 5408*(q-19)^8 + 32*(q-19)^9
theorem d5_r3_link2_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c2 q 5) - lowerS q (r3c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link2_1_0 q*(upperV q (r3c2 q 5) - lowerS q (r3c3 q 5))=n_d5_r3_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link2_1_0,n_d5_r3_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link2_1_0 q := by unfold n_d5_r3_link2_1_0; positivity
  have hd:0<d_d5_r3_link2_1_0 q := by unfold d_d5_r3_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link2_1_1 (q:ℝ):ℝ := 90386581631 + 34451350154*(q-19) + 5626925533*(q-19)^2 + 510524704*(q-19)^3 + 27789224*(q-19)^4 + 907520*(q-19)^5 + 16464*(q-19)^6 + 128*(q-19)^7
private def d_d5_r3_link2_1_1 (q:ℝ):ℝ := 976970142724 + 416914712400*(q-19) + 77835940664*(q-19)^2 + 8303554800*(q-19)^3 + 553626564*(q-19)^4 + 23623200*(q-19)^5 + 629984*(q-19)^6 + 9600*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_link2_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c2 q 5) - lowerS q (r3c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link2_1_1 q*(upperS q (r3c2 q 5) - lowerS q (r3c3 q 5))=n_d5_r3_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link2_1_1,n_d5_r3_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link2_1_1 q := by unfold n_d5_r3_link2_1_1; positivity
  have hd:0<d_d5_r3_link2_1_1 q := by unfold d_d5_r3_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link3_0_0 (q:ℝ):ℝ := 57389408323 + 21862192571*(q-19) + 3565399715*(q-19)^2 + 322775381*(q-19)^3 + 17522720*(q-19)^4 + 570568*(q-19)^5 + 10320*(q-19)^6 + 80*(q-19)^7
private def d_d5_r3_link3_0_0 (q:ℝ):ℝ := 18562432711756 + 8898349678324*(q-19) + 1895797585016*(q-19)^2 + 235603481864*(q-19)^3 + 18822459516*(q-19)^4 + 1002467364*(q-19)^5 + 35592896*(q-19)^6 + 812384*(q-19)^7 + 10816*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_link3_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c3 q 5) - lowerV q (r3c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link3_0_0 q*(upperV q (r3c3 q 5) - lowerV q (r3c4 q 5))=n_d5_r3_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link3_0_0,n_d5_r3_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link3_0_0 q := by unfold n_d5_r3_link3_0_0; positivity
  have hd:0<d_d5_r3_link3_0_0 q := by unfold d_d5_r3_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link3_0_1 (q:ℝ):ℝ := 16279654373580 + 7916194594814*(q-19) + 1710912623334*(q-19)^2 + 215714649197*(q-19)^3 + 17485189546*(q-19)^4 + 944919468*(q-19)^5 + 34045008*(q-19)^6 + 788592*(q-19)^7 + 10656*(q-19)^8 + 64*(q-19)^9
private def d_d5_r3_link3_0_1 (q:ℝ):ℝ := 9281216355878 + 4449174839162*(q-19) + 947898792508*(q-19)^2 + 117801740932*(q-19)^3 + 9411229758*(q-19)^4 + 501233682*(q-19)^5 + 17796448*(q-19)^6 + 406192*(q-19)^7 + 5408*(q-19)^8 + 32*(q-19)^9
theorem d5_r3_link3_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c3 q 5) - lowerV q (r3c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link3_0_1 q*(upperS q (r3c3 q 5) - lowerV q (r3c4 q 5))=n_d5_r3_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link3_0_1,n_d5_r3_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link3_0_1 q := by unfold n_d5_r3_link3_0_1; positivity
  have hd:0<d_d5_r3_link3_0_1 q := by unfold d_d5_r3_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link3_1_0 (q:ℝ):ℝ := 2015432617 + 650038010*(q-19) + 87247803*(q-19)^2 + 6239624*(q-19)^3 + 250840*(q-19)^4 + 5376*(q-19)^5 + 48*(q-19)^6
private def d_d5_r3_link3_1_0 (q:ℝ):ℝ := 488485071362 + 208457356200*(q-19) + 38917970332*(q-19)^2 + 4151777400*(q-19)^3 + 276813282*(q-19)^4 + 11811600*(q-19)^5 + 314992*(q-19)^6 + 4800*(q-19)^7 + 32*(q-19)^8
theorem d5_r3_link3_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c3 q 5) - lowerS q (r3c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link3_1_0 q*(upperV q (r3c3 q 5) - lowerS q (r3c4 q 5))=n_d5_r3_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link3_1_0,n_d5_r3_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link3_1_0 q := by unfold n_d5_r3_link3_1_0; positivity
  have hd:0<d_d5_r3_link3_1_0 q := by unfold d_d5_r3_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link3_1_1 (q:ℝ):ℝ := 1714658198857 + 743400058306*(q-19) + 141025014799*(q-19)^2 + 15289111028*(q-19)^3 + 1036092448*(q-19)^4 + 44941152*(q-19)^5 + 1218480*(q-19)^6 + 18880*(q-19)^7 + 128*(q-19)^8
private def d_d5_r3_link3_1_1 (q:ℝ):ℝ := 976970142724 + 416914712400*(q-19) + 77835940664*(q-19)^2 + 8303554800*(q-19)^3 + 553626564*(q-19)^4 + 23623200*(q-19)^5 + 629984*(q-19)^6 + 9600*(q-19)^7 + 64*(q-19)^8
theorem d5_r3_link3_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c3 q 5) - lowerS q (r3c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link3_1_1 q*(upperS q (r3c3 q 5) - lowerS q (r3c4 q 5))=n_d5_r3_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link3_1_1,n_d5_r3_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link3_1_1 q := by unfold n_d5_r3_link3_1_1; positivity
  have hd:0<d_d5_r3_link3_1_1 q := by unfold d_d5_r3_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link4_0_0 (q:ℝ):ℝ := 9548094300 + 3748018882*(q-19) + 628826724*(q-19)^2 + 58487361*(q-19)^3 + 3258568*(q-19)^4 + 108792*(q-19)^5 + 2016*(q-19)^6 + 16*(q-19)^7
private def d_d5_r3_link4_0_0 (q:ℝ):ℝ := 4640608177939 + 2224587419581*(q-19) + 473949396254*(q-19)^2 + 58900870466*(q-19)^3 + 4705614879*(q-19)^4 + 250616841*(q-19)^5 + 8898224*(q-19)^6 + 203096*(q-19)^7 + 2704*(q-19)^8 + 16*(q-19)^9
theorem d5_r3_link4_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c4 q 5) - lowerV q (r3c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link4_0_0 q*(upperV q (r3c4 q 5) - lowerV q (r3c5 q 5))=n_d5_r3_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link4_0_0,n_d5_r3_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link4_0_0 q := by unfold n_d5_r3_link4_0_0; positivity
  have hd:0<d_d5_r3_link4_0_0 q := by unfold d_d5_r3_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link4_0_1 (q:ℝ):ℝ := 1687928219933 + 734133838829*(q-19) + 139656274169*(q-19)^2 + 15177606939*(q-19)^3 + 1030693000*(q-19)^4 + 44786168*(q-19)^5 + 1216048*(q-19)^6 + 18864*(q-19)^7 + 128*(q-19)^8
private def d_d5_r3_link4_0_1 (q:ℝ):ℝ := 18562432711756 + 8898349678324*(q-19) + 1895797585016*(q-19)^2 + 235603481864*(q-19)^3 + 18822459516*(q-19)^4 + 1002467364*(q-19)^5 + 35592896*(q-19)^6 + 812384*(q-19)^7 + 10816*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_link4_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c4 q 5) - lowerV q (r3c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link4_0_1 q*(upperS q (r3c4 q 5) - lowerV q (r3c5 q 5))=n_d5_r3_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link4_0_1,n_d5_r3_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link4_0_1 q := by unfold n_d5_r3_link4_0_1; positivity
  have hd:0<d_d5_r3_link4_0_1 q := by unfold d_d5_r3_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link4_1_0 (q:ℝ):ℝ := 8676215611 + 3495617383*(q-19) + 597758179*(q-19)^2 + 56395953*(q-19)^3 + 3177088*(q-19)^4 + 107048*(q-19)^5 + 2000*(q-19)^6 + 16*(q-19)^7
private def d_d5_r3_link4_1_0 (q:ℝ):ℝ := 18562432711756 + 8898349678324*(q-19) + 1895797585016*(q-19)^2 + 235603481864*(q-19)^3 + 18822459516*(q-19)^4 + 1002467364*(q-19)^5 + 35592896*(q-19)^6 + 812384*(q-19)^7 + 10816*(q-19)^8 + 64*(q-19)^9
theorem d5_r3_link4_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c4 q 5) - lowerS q (r3c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link4_1_0 q*(upperV q (r3c4 q 5) - lowerS q (r3c5 q 5))=n_d5_r3_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link4_1_0,n_d5_r3_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link4_1_0 q := by unfold n_d5_r3_link4_1_0; positivity
  have hd:0<d_d5_r3_link4_1_0 q := by unfold d_d5_r3_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link4_1_1 (q:ℝ):ℝ := 21821211294 + 8359901783*(q-19) + 1372356820*(q-19)^2 + 125139818*(q-19)^3 + 6845744*(q-19)^4 + 224672*(q-19)^5 + 4096*(q-19)^6 + 32*(q-19)^7
private def d_d5_r3_link4_1_1 (q:ℝ):ℝ := 244242535681 + 104228678100*(q-19) + 19458985166*(q-19)^2 + 2075888700*(q-19)^3 + 138406641*(q-19)^4 + 5905800*(q-19)^5 + 157496*(q-19)^6 + 2400*(q-19)^7 + 16*(q-19)^8
theorem d5_r3_link4_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c4 q 5) - lowerS q (r3c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link4_1_1 q*(upperS q (r3c4 q 5) - lowerS q (r3c5 q 5))=n_d5_r3_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link4_1_1,n_d5_r3_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link4_1_1 q := by unfold n_d5_r3_link4_1_1; positivity
  have hd:0<d_d5_r3_link4_1_1 q := by unfold d_d5_r3_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link5_0_0 (q:ℝ):ℝ := 137236186350 + 53166183950*(q-19) + 8800917518*(q-19)^2 + 807345741*(q-19)^3 + 44343760*(q-19)^4 + 1458816*(q-19)^5 + 26624*(q-19)^6 + 208*(q-19)^7
private def d_d5_r3_link5_0_0 (q:ℝ):ℝ := 60327906313207 + 28919636454553*(q-19) + 6161342151302*(q-19)^2 + 765711316058*(q-19)^3 + 61172993427*(q-19)^4 + 3258018933*(q-19)^5 + 115676912*(q-19)^6 + 2640248*(q-19)^7 + 35152*(q-19)^8 + 208*(q-19)^9
theorem d5_r3_link5_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c5 q 5) - lowerV q (r3c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link5_0_0 q*(upperV q (r3c5 q 5) - lowerV q (r3c6 q 5))=n_d5_r3_link5_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link5_0_0,n_d5_r3_link5_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link5_0_0 q := by unfold n_d5_r3_link5_0_0; positivity
  have hd:0<d_d5_r3_link5_0_0 q := by unfold d_d5_r3_link5_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link5_0_1 (q:ℝ):ℝ := 22628782206185 + 9800273136157*(q-19) + 1856615584589*(q-19)^2 + 200959862963*(q-19)^3 + 13593431720*(q-19)^4 + 588424024*(q-19)^5 + 15918448*(q-19)^6 + 246064*(q-19)^7 + 1664*(q-19)^8
private def d_d5_r3_link5_0_1 (q:ℝ):ℝ := 241311625252828 + 115678545818212*(q-19) + 24645368605208*(q-19)^2 + 3062845264232*(q-19)^3 + 244691973708*(q-19)^4 + 13032075732*(q-19)^5 + 462707648*(q-19)^6 + 10560992*(q-19)^7 + 140608*(q-19)^8 + 832*(q-19)^9
theorem d5_r3_link5_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c5 q 5) - lowerV q (r3c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link5_0_1 q*(upperS q (r3c5 q 5) - lowerV q (r3c6 q 5))=n_d5_r3_link5_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link5_0_1,n_d5_r3_link5_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link5_0_1 q := by unfold n_d5_r3_link5_0_1; positivity
  have hd:0<d_d5_r3_link5_0_1 q := by unfold d_d5_r3_link5_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link5_1_0 (q:ℝ):ℝ := 22329737328703 + 9686545500967*(q-19) + 1838083390519*(q-19)^2 + 199282507257*(q-19)^3 + 13502359336*(q-19)^4 + 585457736*(q-19)^5 + 15864784*(q-19)^6 + 245648*(q-19)^7 + 1664*(q-19)^8
private def d_d5_r3_link5_1_0 (q:ℝ):ℝ := 241311625252828 + 115678545818212*(q-19) + 24645368605208*(q-19)^2 + 3062845264232*(q-19)^3 + 244691973708*(q-19)^4 + 13032075732*(q-19)^5 + 462707648*(q-19)^6 + 10560992*(q-19)^7 + 140608*(q-19)^8 + 832*(q-19)^9
theorem d5_r3_link5_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c5 q 5) - lowerS q (r3c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link5_1_0 q*(upperV q (r3c5 q 5) - lowerS q (r3c6 q 5))=n_d5_r3_link5_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link5_1_0,n_d5_r3_link5_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link5_1_0 q := by unfold n_d5_r3_link5_1_0; positivity
  have hd:0<d_d5_r3_link5_1_0 q := by unfold d_d5_r3_link5_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link5_1_1 (q:ℝ):ℝ := 584336510388 + 222852734997*(q-19) + 36422162698*(q-19)^2 + 3306899164*(q-19)^3 + 180142360*(q-19)^4 + 5887856*(q-19)^5 + 106912*(q-19)^6 + 832*(q-19)^7
private def d_d5_r3_link5_1_1 (q:ℝ):ℝ := 3175152963853 + 1354972815300*(q-19) + 252966807158*(q-19)^2 + 26986553100*(q-19)^3 + 1799286333*(q-19)^4 + 76775400*(q-19)^5 + 2047448*(q-19)^6 + 31200*(q-19)^7 + 208*(q-19)^8
theorem d5_r3_link5_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c5 q 5) - lowerS q (r3c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link5_1_1 q*(upperS q (r3c5 q 5) - lowerS q (r3c6 q 5))=n_d5_r3_link5_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link5_1_1,n_d5_r3_link5_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link5_1_1 q := by unfold n_d5_r3_link5_1_1; positivity
  have hd:0<d_d5_r3_link5_1_1 q := by unfold d_d5_r3_link5_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link6_0_0 (q:ℝ):ℝ := 375996362857 + 149465340785*(q-19) + 25252603933*(q-19)^2 + 2353698871*(q-19)^3 + 130839744*(q-19)^4 + 4341336*(q-19)^5 + 79664*(q-19)^6 + 624*(q-19)^7
private def d_d5_r3_link6_0_0 (q:ℝ):ℝ := 241311625252828 + 115678545818212*(q-19) + 24645368605208*(q-19)^2 + 3062845264232*(q-19)^3 + 244691973708*(q-19)^4 + 13032075732*(q-19)^5 + 462707648*(q-19)^6 + 10560992*(q-19)^7 + 140608*(q-19)^8 + 832*(q-19)^9
theorem d5_r3_link6_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c6 q 5) - lowerV q (r3c7 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link6_0_0 q*(upperV q (r3c6 q 5) - lowerV q (r3c7 q 5))=n_d5_r3_link6_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link6_0_0,n_d5_r3_link6_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link6_0_0 q := by unfold n_d5_r3_link6_0_0; positivity
  have hd:0<d_d5_r3_link6_0_0 q := by unfold d_d5_r3_link6_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link6_0_1 (q:ℝ):ℝ := 7666608939 + 2589626374*(q-19) + 359931893*(q-19)^2 + 26394616*(q-19)^3 + 1078408*(q-19)^4 + 23296*(q-19)^5 + 208*(q-19)^6
private def d_d5_r3_link6_0_1 (q:ℝ):ℝ := 6350305927706 + 2709945630600*(q-19) + 505933614316*(q-19)^2 + 53973106200*(q-19)^3 + 3598572666*(q-19)^4 + 153550800*(q-19)^5 + 4094896*(q-19)^6 + 62400*(q-19)^7 + 416*(q-19)^8
theorem d5_r3_link6_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c6 q 5) - lowerV q (r3c7 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link6_0_1 q*(upperS q (r3c6 q 5) - lowerV q (r3c7 q 5))=n_d5_r3_link6_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link6_0_1,n_d5_r3_link6_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link6_0_1 q := by unfold n_d5_r3_link6_0_1; positivity
  have hd:0<d_d5_r3_link6_0_1 q := by unfold d_d5_r3_link6_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link6_1_0 (q:ℝ):ℝ := 205601507897824 + 100320769284044*(q-19) + 21755452411692*(q-19)^2 + 2752074508107*(q-19)^3 + 223803544872*(q-19)^4 + 12133453468*(q-19)^5 + 438544704*(q-19)^6 + 10189712*(q-19)^7 + 138112*(q-19)^8 + 832*(q-19)^9
private def d_d5_r3_link6_1_0 (q:ℝ):ℝ := 120655812626414 + 57839272909106*(q-19) + 12322684302604*(q-19)^2 + 1531422632116*(q-19)^3 + 122345986854*(q-19)^4 + 6516037866*(q-19)^5 + 231353824*(q-19)^6 + 5280496*(q-19)^7 + 70304*(q-19)^8 + 416*(q-19)^9
theorem d5_r3_link6_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c6 q 5) - lowerS q (r3c7 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link6_1_0 q*(upperV q (r3c6 q 5) - lowerS q (r3c7 q 5))=n_d5_r3_link6_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link6_1_0,n_d5_r3_link6_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link6_1_0 q := by unfold n_d5_r3_link6_1_0; positivity
  have hd:0<d_d5_r3_link6_1_0 q := by unfold d_d5_r3_link6_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link6_1_1 (q:ℝ):ℝ := 21637807924867 + 9419368648554*(q-19) + 1793954749241*(q-19)^2 + 195240180384*(q-19)^3 + 13280517808*(q-19)^4 + 578162624*(q-19)^5 + 15731664*(q-19)^6 + 244608*(q-19)^7 + 1664*(q-19)^8
private def d_d5_r3_link6_1_1 (q:ℝ):ℝ := 12700611855412 + 5419891261200*(q-19) + 1011867228632*(q-19)^2 + 107946212400*(q-19)^3 + 7197145332*(q-19)^4 + 307101600*(q-19)^5 + 8189792*(q-19)^6 + 124800*(q-19)^7 + 832*(q-19)^8
theorem d5_r3_link6_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c6 q 5) - lowerS q (r3c7 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link6_1_1 q*(upperS q (r3c6 q 5) - lowerS q (r3c7 q 5))=n_d5_r3_link6_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link6_1_1,n_d5_r3_link6_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link6_1_1 q := by unfold n_d5_r3_link6_1_1; positivity
  have hd:0<d_d5_r3_link6_1_1 q := by unfold d_d5_r3_link6_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link7_0_0 (q:ℝ):ℝ := 573197855299 + 219502935490*(q-19) + 35998483149*(q-19)^2 + 3278011596*(q-19)^3 + 179021192*(q-19)^4 + 5864352*(q-19)^5 + 106704*(q-19)^6 + 832*(q-19)^7
private def d_d5_r3_link7_0_0 (q:ℝ):ℝ := 12700611855412 + 5419891261200*(q-19) + 1011867228632*(q-19)^2 + 107946212400*(q-19)^3 + 7197145332*(q-19)^4 + 307101600*(q-19)^5 + 8189792*(q-19)^6 + 124800*(q-19)^7 + 832*(q-19)^8
theorem d5_r3_link7_0_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c7 q 5) - lowerV q (r3c8 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link7_0_0 q*(upperV q (r3c7 q 5) - lowerV q (r3c8 q 5))=n_d5_r3_link7_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link7_0_0,n_d5_r3_link7_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link7_0_0 q := by unfold n_d5_r3_link7_0_0; positivity
  have hd:0<d_d5_r3_link7_0_0 q := by unfold d_d5_r3_link7_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link7_0_1 (q:ℝ):ℝ := 17022381801 + 5511137383*(q-19) + 742765898*(q-19)^2 + 53351928*(q-19)^3 + 2154464*(q-19)^4 + 46384*(q-19)^5 + 416*(q-19)^6
private def d_d5_r3_link7_0_1 (q:ℝ):ℝ := 334226627774 + 125037842254*(q-19) + 20047145898*(q-19)^2 + 1785576858*(q-19)^3 + 95420832*(q-19)^4 + 3059472*(q-19)^5 + 54496*(q-19)^6 + 416*(q-19)^7
theorem d5_r3_link7_0_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c7 q 5) - lowerV q (r3c8 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link7_0_1 q*(upperS q (r3c7 q 5) - lowerV q (r3c8 q 5))=n_d5_r3_link7_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link7_0_1,n_d5_r3_link7_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link7_0_1 q := by unfold n_d5_r3_link7_0_1; positivity
  have hd:0<d_d5_r3_link7_0_1 q := by unfold d_d5_r3_link7_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link7_1_0 (q:ℝ):ℝ := 414408256938056 + 202004030056966*(q-19) + 43764593936809*(q-19)^2 + 5531167093610*(q-19)^3 + 449406847109*(q-19)^4 + 24343675616*(q-19)^5 + 879136648*(q-19)^6 + 20410624*(q-19)^7 + 276432*(q-19)^8 + 1664*(q-19)^9
private def d_d5_r3_link7_1_0 (q:ℝ):ℝ := 12700611855412 + 5419891261200*(q-19) + 1011867228632*(q-19)^2 + 107946212400*(q-19)^3 + 7197145332*(q-19)^4 + 307101600*(q-19)^5 + 8189792*(q-19)^6 + 124800*(q-19)^7 + 832*(q-19)^8
theorem d5_r3_link7_1_0 {q:ℝ} (hq:19≤q) : 0 < upperV q (r3c7 q 5) - lowerS q (r3c8 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link7_1_0 q*(upperV q (r3c7 q 5) - lowerS q (r3c8 q 5))=n_d5_r3_link7_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link7_1_0,n_d5_r3_link7_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link7_1_0 q := by unfold n_d5_r3_link7_1_0; positivity
  have hd:0<d_d5_r3_link7_1_0 q := by unfold d_d5_r3_link7_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r3_link7_1_1 (q:ℝ):ℝ := 21814837346905 + 9484903039933*(q-19) + 1804365252243*(q-19)^2 + 196159828149*(q-19)^3 + 13329293224*(q-19)^4 + 579715240*(q-19)^5 + 15759120*(q-19)^6 + 244816*(q-19)^7 + 1664*(q-19)^8
private def d_d5_r3_link7_1_1 (q:ℝ):ℝ := 668453255548 + 250075684508*(q-19) + 40094291796*(q-19)^2 + 3571153716*(q-19)^3 + 190841664*(q-19)^4 + 6118944*(q-19)^5 + 108992*(q-19)^6 + 832*(q-19)^7
theorem d5_r3_link7_1_1 {q:ℝ} (hq:19≤q) : 0 < upperS q (r3c7 q 5) - lowerS q (r3c8 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-19 := by linarith
  have he:d_d5_r3_link7_1_1 q*(upperS q (r3c7 q 5) - lowerS q (r3c8 q 5))=n_d5_r3_link7_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d5_r3_link7_1_1,n_d5_r3_link7_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r3_link7_1_1 q := by unfold n_d5_r3_link7_1_1; positivity
  have hd:0<d_d5_r3_link7_1_1 q := by unfold d_d5_r3_link7_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d5_r3_start_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_start_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_finish_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_finish_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link4_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link5_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link5_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link5_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link5_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link6_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link6_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link6_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link6_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link7_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link7_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link7_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r3_link7_1_1
