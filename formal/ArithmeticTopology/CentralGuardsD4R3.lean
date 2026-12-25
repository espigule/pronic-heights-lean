import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d4_r3_start_0 (q:ℝ):ℝ := 2056742235065923 + 147204139889490*(q-99) + 4515024837388*(q-99)^2 + 76931683720*(q-99)^3 + 786465671*(q-99)^4 + 4823746*(q-99)^5 + 16436*(q-99)^6 + 24*(q-99)^7
private def d_d4_r3_start_0 (q:ℝ):ℝ := 287889300111459816 + 23337738866950596*(q-99) + 827693053945560*(q-99)^2 + 16774169299272*(q-99)^3 + 212467240264*(q-99)^4 + 1722352868*(q-99)^5 + 8726328*(q-99)^6 + 25264*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_start_0 {q:ℝ} (hq:99≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)))=n_d4_r3_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_start_0,n_d4_r3_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_start_0 q := by unfold n_d4_r3_start_0; positivity
  have hd:0<d_d4_r3_start_0 q := by unfold d_d4_r3_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_start_1 (q:ℝ):ℝ := 690347613922063 + 49359277499812*(q-99) + 1512423755806*(q-99)^2 + 25744622322*(q-99)^3 + 262925049*(q-99)^4 + 1611054*(q-99)^5 + 5484*(q-99)^6 + 8*(q-99)^7
private def d_d4_r3_start_1 (q:ℝ):ℝ := 2907972728398584 + 206361274126788*(q-99) + 6276078584028*(q-99)^2 + 106041320356*(q-99)^3 + 1075009292*(q-99)^4 + 6538824*(q-99)^5 + 22096*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_start_1 {q:ℝ} (hq:99≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)))=n_d4_r3_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_start_1,n_d4_r3_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_start_1 q := by unfold n_d4_r3_start_1; positivity
  have hd:0<d_d4_r3_start_1 q := by unfold d_d4_r3_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_finish_0 (q:ℝ):ℝ := 64352779298282845 + 4584847462681380*(q-99) + 139991942055582*(q-99)^2 + 2374685579486*(q-99)^3 + 24168959859*(q-99)^4 + 147590586*(q-99)^5 + 500708*(q-99)^6 + 728*(q-99)^7
private def d_d4_r3_finish_0 (q:ℝ):ℝ := 37803645469181592 + 2682696563648244*(q-99) + 81589021592364*(q-99)^2 + 1378537164628*(q-99)^3 + 13975120796*(q-99)^4 + 85004712*(q-99)^5 + 287248*(q-99)^6 + 416*(q-99)^7
theorem d4_r3_finish_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c8 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_finish_0 q*(upperV q (r3c8 q 4))=n_d4_r3_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_finish_0,n_d4_r3_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_finish_0 q := by unfold n_d4_r3_finish_0; positivity
  have hd:0<d_d4_r3_finish_0 q := by unfold d_d4_r3_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_finish_1 (q:ℝ):ℝ := 564090439994605 + 34420185338470*(q-99) + 875111374187*(q-99)^2 + 11866133648*(q-99)^3 + 90505480*(q-99)^4 + 368160*(q-99)^5 + 624*(q-99)^6
private def d_d4_r3_finish_1 (q:ℝ):ℝ := 381855004739208 + 23240823827364*(q-99) + 589375735000*(q-99)^2 + 7971327572*(q-99)^3 + 60644376*(q-99)^4 + 246064*(q-99)^5 + 416*(q-99)^6
theorem d4_r3_finish_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c8 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_finish_1 q*(upperS q (r3c8 q 4))=n_d4_r3_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_finish_1,n_d4_r3_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_finish_1 q := by unfold n_d4_r3_finish_1; positivity
  have hd:0<d_d4_r3_finish_1 q := by unfold d_d4_r3_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_first_0_0 (q:ℝ):ℝ := 7047079304068 + 431898118234*(q-99) + 11028698552*(q-99)^2 + 150192853*(q-99)^3 + 1150486*(q-99)^4 + 4700*(q-99)^5 + 8*(q-99)^6
private def d_d4_r3_first_0_0 (q:ℝ):ℝ := 734411479876173 + 52041053437362*(q-99) + 1580430714786*(q-99)^2 + 26664404184*(q-99)^3 + 269922509*(q-99)^4 + 1639446*(q-99)^5 + 5532*(q-99)^6 + 8*(q-99)^7
theorem d4_r3_first_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r3_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_first_0_0,n_d4_r3_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_first_0_0 q := by unfold n_d4_r3_first_0_0; positivity
  have hd:0<d_d4_r3_first_0_0 q := by unfold d_d4_r3_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_first_0_1 (q:ℝ):ℝ := 5051715625926587 + 358871167880854*(q-99) + 10925931659816*(q-99)^2 + 184800405336*(q-99)^3 + 1875407499*(q-99)^4 + 11419226*(q-99)^5 + 38628*(q-99)^6 + 56*(q-99)^7
private def d_d4_r3_first_0_1 (q:ℝ):ℝ := 2937645919504692 + 208164213749448*(q-99) + 6321722859144*(q-99)^2 + 106657616736*(q-99)^3 + 1079690036*(q-99)^4 + 6557784*(q-99)^5 + 22128*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_first_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r3_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_first_0_1,n_d4_r3_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_first_0_1 q := by unfold n_d4_r3_first_0_1; positivity
  have hd:0<d_d4_r3_first_0_1 q := by unfold d_d4_r3_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_first_1_0 (q:ℝ):ℝ := 675219666978749 + 48442970822974*(q-99) + 1489299326332*(q-99)^2 + 25433393948*(q-99)^3 + 260568981*(q-99)^4 + 1601542*(q-99)^5 + 5468*(q-99)^6 + 8*(q-99)^7
private def d_d4_r3_first_1_0 (q:ℝ):ℝ := 2937645919504692 + 208164213749448*(q-99) + 6321722859144*(q-99)^2 + 106657616736*(q-99)^3 + 1079690036*(q-99)^4 + 6557784*(q-99)^5 + 22128*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_first_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r3_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_first_1_0,n_d4_r3_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_first_1_0 q := by unfold n_d4_r3_first_1_0; positivity
  have hd:0<d_d4_r3_first_1_0 q := by unfold d_d4_r3_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_first_1_1 (q:ℝ):ℝ := 14390775191134 + 878847084511*(q-99) + 22362949126*(q-99)^2 + 303487958*(q-99)^3 + 2316724*(q-99)^4 + 9432*(q-99)^5 + 16*(q-99)^6
private def d_d4_r3_first_1_1 (q:ℝ):ℝ := 7418297776527 + 450734905665*(q-99) + 11411068779*(q-99)^2 + 154074095*(q-99)^3 + 1170186*(q-99)^4 + 4740*(q-99)^5 + 8*(q-99)^6
theorem d4_r3_first_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r3_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_first_1_1,n_d4_r3_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_first_1_1 q := by unfold n_d4_r3_first_1_1; positivity
  have hd:0<d_d4_r3_first_1_1 q := by unfold d_d4_r3_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_last_0_0 (q:ℝ):ℝ := 7047079304068 + 431898118234*(q-99) + 11028698552*(q-99)^2 + 150192853*(q-99)^3 + 1150486*(q-99)^4 + 4700*(q-99)^5 + 8*(q-99)^6
private def d_d4_r3_last_0_0 (q:ℝ):ℝ := 734411479876173 + 52041053437362*(q-99) + 1580430714786*(q-99)^2 + 26664404184*(q-99)^3 + 269922509*(q-99)^4 + 1639446*(q-99)^5 + 5532*(q-99)^6 + 8*(q-99)^7
theorem d4_r3_last_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r3c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_last_0_0 q*(upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r3c0 q 4))=n_d4_r3_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_last_0_0,n_d4_r3_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_last_0_0 q := by unfold n_d4_r3_last_0_0; positivity
  have hd:0<d_d4_r3_last_0_0 q := by unfold d_d4_r3_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_last_0_1 (q:ℝ):ℝ := 5697931787792939 + 405545158295224*(q-99) + 12370275669573*(q-99)^2 + 209624493054*(q-99)^3 + 2131331204*(q-99)^4 + 13001880*(q-99)^5 + 44064*(q-99)^6 + 64*(q-99)^7
private def d_d4_r3_last_0_1 (q:ℝ):ℝ := 2937645919504692 + 208164213749448*(q-99) + 6321722859144*(q-99)^2 + 106657616736*(q-99)^3 + 1079690036*(q-99)^4 + 6557784*(q-99)^5 + 22128*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_last_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r3c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_last_0_1 q*(upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r3c0 q 4))=n_d4_r3_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_last_0_1,n_d4_r3_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_last_0_1 q := by unfold n_d4_r3_last_0_1; positivity
  have hd:0<d_d4_r3_last_0_1 q := by unfold d_d4_r3_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_last_1_0 (q:ℝ):ℝ := 29003505112397 + 1768980408604*(q-99) + 44955316575*(q-99)^2 + 609306230*(q-99)^3 + 4645276*(q-99)^4 + 18888*(q-99)^5 + 32*(q-99)^6
private def d_d4_r3_last_1_0 (q:ℝ):ℝ := 2937645919504692 + 208164213749448*(q-99) + 6321722859144*(q-99)^2 + 106657616736*(q-99)^3 + 1079690036*(q-99)^4 + 6557784*(q-99)^5 + 22128*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_last_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r3c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_last_1_0 q*(upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r3c0 q 4))=n_d4_r3_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_last_1_0,n_d4_r3_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_last_1_0 q := by unfold n_d4_r3_last_1_0; positivity
  have hd:0<d_d4_r3_last_1_0 q := by unfold d_d4_r3_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_last_1_1 (q:ℝ):ℝ := 14390775191134 + 878847084511*(q-99) + 22362949126*(q-99)^2 + 303487958*(q-99)^3 + 2316724*(q-99)^4 + 9432*(q-99)^5 + 16*(q-99)^6
private def d_d4_r3_last_1_1 (q:ℝ):ℝ := 7418297776527 + 450734905665*(q-99) + 11411068779*(q-99)^2 + 154074095*(q-99)^3 + 1170186*(q-99)^4 + 4740*(q-99)^5 + 8*(q-99)^6
theorem d4_r3_last_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r3c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_last_1_1 q*(upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r3c0 q 4))=n_d4_r3_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_last_1_1,n_d4_r3_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_last_1_1 q := by unfold n_d4_r3_last_1_1; positivity
  have hd:0<d_d4_r3_last_1_1 q := by unfold d_d4_r3_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link0_0_0 (q:ℝ):ℝ := 36216027708599 + 2210619261193*(q-99) + 56208956941*(q-99)^2 + 762057471*(q-99)^3 + 5810138*(q-99)^4 + 23620*(q-99)^5 + 40*(q-99)^6
private def d_d4_r3_link0_0_0 (q:ℝ):ℝ := 290826946030964508 + 23545903080700044*(q-99) + 834014776804704*(q-99)^2 + 16880826916008*(q-99)^3 + 213546930300*(q-99)^4 + 1728910652*(q-99)^5 + 8748456*(q-99)^6 + 25296*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_link0_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c0 q 4) - lowerV q (r3c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link0_0_0 q*(upperV q (r3c0 q 4) - lowerV q (r3c1 q 4))=n_d4_r3_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link0_0_0,n_d4_r3_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link0_0_0 q := by unfold n_d4_r3_link0_0_0; positivity
  have hd:0<d_d4_r3_link0_0_0 q := by unfold d_d4_r3_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link0_0_1 (q:ℝ):ℝ := 282124396171598608 + 22928127190185580*(q-99) + 815219890012196*(q-99)^2 + 16563156347875*(q-99)^3 + 210325368906*(q-99)^4 + 1709308312*(q-99)^5 + 8682192*(q-99)^6 + 25200*(q-99)^7 + 32*(q-99)^8
private def d_d4_r3_link0_0_1 (q:ℝ):ℝ := 145413473015482254 + 11772951540350022*(q-99) + 417007388402352*(q-99)^2 + 8440413458004*(q-99)^3 + 106773465150*(q-99)^4 + 864455326*(q-99)^5 + 4374228*(q-99)^6 + 12648*(q-99)^7 + 16*(q-99)^8
theorem d4_r3_link0_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c0 q 4) - lowerV q (r3c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link0_0_1 q*(upperS q (r3c0 q 4) - lowerV q (r3c1 q 4))=n_d4_r3_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link0_0_1,n_d4_r3_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link0_0_1 q := by unfold n_d4_r3_link0_0_1; positivity
  have hd:0<d_d4_r3_link0_0_1 q := by unfold d_d4_r3_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link0_1_0 (q:ℝ):ℝ := 224114045861 + 11367262752*(q-99) + 230551023*(q-99)^2 + 2337298*(q-99)^3 + 11844*(q-99)^4 + 24*(q-99)^5
private def d_d4_r3_link0_1_0 (q:ℝ):ℝ := 1468822959752346 + 104082106874724*(q-99) + 3160861429572*(q-99)^2 + 53328808368*(q-99)^3 + 539845018*(q-99)^4 + 3278892*(q-99)^5 + 11064*(q-99)^6 + 16*(q-99)^7
theorem d4_r3_link0_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c0 q 4) - lowerS q (r3c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link0_1_0 q*(upperV q (r3c0 q 4) - lowerS q (r3c1 q 4))=n_d4_r3_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link0_1_0,n_d4_r3_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link0_1_0 q := by unfold n_d4_r3_link0_1_0; positivity
  have hd:0<d_d4_r3_link0_1_0 q := by unfold d_d4_r3_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link0_1_1 (q:ℝ):ℝ := 5699565160571405 + 405628056026820*(q-99) + 12371958572411*(q-99)^2 + 209641575282*(q-99)^3 + 2131417900*(q-99)^4 + 13002056*(q-99)^5 + 44064*(q-99)^6 + 64*(q-99)^7
private def d_d4_r3_link0_1_1 (q:ℝ):ℝ := 2937645919504692 + 208164213749448*(q-99) + 6321722859144*(q-99)^2 + 106657616736*(q-99)^3 + 1079690036*(q-99)^4 + 6557784*(q-99)^5 + 22128*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_link0_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c0 q 4) - lowerS q (r3c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link0_1_1 q*(upperS q (r3c0 q 4) - lowerS q (r3c1 q 4))=n_d4_r3_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link0_1_1,n_d4_r3_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link0_1_1 q := by unfold n_d4_r3_link0_1_1; positivity
  have hd:0<d_d4_r3_link0_1_1 q := by unfold d_d4_r3_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link1_0_0 (q:ℝ):ℝ := 7014368584180 + 430573101442*(q-99) + 11008571456*(q-99)^2 + 150056973*(q-99)^3 + 1150142*(q-99)^4 + 4700*(q-99)^5 + 8*(q-99)^6
private def d_d4_r3_link1_0_0 (q:ℝ):ℝ := 72706736507741127 + 5886475770175011*(q-99) + 208503694201176*(q-99)^2 + 4220206729002*(q-99)^3 + 53386732575*(q-99)^4 + 432227663*(q-99)^5 + 2187114*(q-99)^6 + 6324*(q-99)^7 + 8*(q-99)^8
theorem d4_r3_link1_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c1 q 4) - lowerV q (r3c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link1_0_0 q*(upperV q (r3c1 q 4) - lowerV q (r3c2 q 4))=n_d4_r3_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link1_0_0,n_d4_r3_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link1_0_0 q := by unfold n_d4_r3_link1_0_0; positivity
  have hd:0<d_d4_r3_link1_0_0 q := by unfold d_d4_r3_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link1_0_1 (q:ℝ):ℝ := 5719831041340649 + 406880674987327*(q-99) + 12404197607439*(q-99)^2 + 210083833817*(q-99)^3 + 2134828542*(q-99)^4 + 13016076*(q-99)^5 + 44088*(q-99)^6 + 64*(q-99)^7
private def d_d4_r3_link1_0_1 (q:ℝ):ℝ := 290826946030964508 + 23545903080700044*(q-99) + 834014776804704*(q-99)^2 + 16880826916008*(q-99)^3 + 213546930300*(q-99)^4 + 1728910652*(q-99)^5 + 8748456*(q-99)^6 + 25296*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_link1_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c1 q 4) - lowerV q (r3c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link1_0_1 q*(upperS q (r3c1 q 4) - lowerV q (r3c2 q 4))=n_d4_r3_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link1_0_1,n_d4_r3_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link1_0_1 q := by unfold n_d4_r3_link1_0_1; positivity
  have hd:0<d_d4_r3_link1_0_1 q := by unfold d_d4_r3_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link1_1_0 (q:ℝ):ℝ := 6842565805583 + 422863582165*(q-99) + 10872361941*(q-99)^2 + 148878427*(q-99)^3 + 1145186*(q-99)^4 + 4692*(q-99)^5 + 8*(q-99)^6
private def d_d4_r3_link1_1_0 (q:ℝ):ℝ := 290826946030964508 + 23545903080700044*(q-99) + 834014776804704*(q-99)^2 + 16880826916008*(q-99)^3 + 213546930300*(q-99)^4 + 1728910652*(q-99)^5 + 8748456*(q-99)^6 + 25296*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_link1_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c1 q 4) - lowerS q (r3c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link1_1_0 q*(upperV q (r3c1 q 4) - lowerS q (r3c2 q 4))=n_d4_r3_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link1_1_0,n_d4_r3_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link1_1_0 q := by unfold n_d4_r3_link1_1_0; positivity
  have hd:0<d_d4_r3_link1_1_0 q := by unfold d_d4_r3_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link1_1_1 (q:ℝ):ℝ := 14390444779822 + 878837037991*(q-99) + 22362847302*(q-99)^2 + 303487614*(q-99)^3 + 2316724*(q-99)^4 + 9432*(q-99)^5 + 16*(q-99)^6
private def d_d4_r3_link1_1_1 (q:ℝ):ℝ := 734411479876173 + 52041053437362*(q-99) + 1580430714786*(q-99)^2 + 26664404184*(q-99)^3 + 269922509*(q-99)^4 + 1639446*(q-99)^5 + 5532*(q-99)^6 + 8*(q-99)^7
theorem d4_r3_link1_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c1 q 4) - lowerS q (r3c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link1_1_1 q*(upperS q (r3c1 q 4) - lowerS q (r3c2 q 4))=n_d4_r3_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link1_1_1,n_d4_r3_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link1_1_1 q := by unfold n_d4_r3_link1_1_1; positivity
  have hd:0<d_d4_r3_link1_1_1 q := by unfold d_d4_r3_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link2_0_0 (q:ℝ):ℝ := 2841231774845081 + 202307156539567*(q-99) + 6173455618411*(q-99)^2 + 104655692505*(q-99)^3 + 1064484202*(q-99)^4 + 6496180*(q-99)^5 + 22024*(q-99)^6 + 32*(q-99)^7
private def d_d4_r3_link2_0_0 (q:ℝ):ℝ := 290826946030964508 + 23545903080700044*(q-99) + 834014776804704*(q-99)^2 + 16880826916008*(q-99)^3 + 213546930300*(q-99)^4 + 1728910652*(q-99)^5 + 8748456*(q-99)^6 + 25296*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_link2_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c2 q 4) - lowerV q (r3c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link2_0_0 q*(upperV q (r3c2 q 4) - lowerV q (r3c3 q 4))=n_d4_r3_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link2_0_0,n_d4_r3_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link2_0_0 q := by unfold n_d4_r3_link2_0_0; positivity
  have hd:0<d_d4_r3_link2_0_0 q := by unfold d_d4_r3_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link2_0_1 (q:ℝ):ℝ := 43244337392687 + 2640225353610*(q-99) + 67164165797*(q-99)^2 + 911233060*(q-99)^3 + 6954096*(q-99)^4 + 28304*(q-99)^5 + 48*(q-99)^6
private def d_d4_r3_link2_0_1 (q:ℝ):ℝ := 1468822959752346 + 104082106874724*(q-99) + 3160861429572*(q-99)^2 + 53328808368*(q-99)^3 + 539845018*(q-99)^4 + 3278892*(q-99)^5 + 11064*(q-99)^6 + 16*(q-99)^7
theorem d4_r3_link2_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c2 q 4) - lowerV q (r3c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link2_0_1 q*(upperS q (r3c2 q 4) - lowerV q (r3c3 q 4))=n_d4_r3_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link2_0_1,n_d4_r3_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link2_0_1 q := by unfold n_d4_r3_link2_0_1; positivity
  have hd:0<d_d4_r3_link2_0_1 q := by unfold d_d4_r3_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link2_1_0 (q:ℝ):ℝ := 6981324081436 + 429237970018*(q-99) + 10988342192*(q-99)^2 + 149920749*(q-99)^3 + 1149798*(q-99)^4 + 4700*(q-99)^5 + 8*(q-99)^6
private def d_d4_r3_link2_1_0 (q:ℝ):ℝ := 145413473015482254 + 11772951540350022*(q-99) + 417007388402352*(q-99)^2 + 8440413458004*(q-99)^3 + 106773465150*(q-99)^4 + 864455326*(q-99)^5 + 4374228*(q-99)^6 + 12648*(q-99)^7 + 16*(q-99)^8
theorem d4_r3_link2_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c2 q 4) - lowerS q (r3c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link2_1_0 q*(upperV q (r3c2 q 4) - lowerS q (r3c3 q 4))=n_d4_r3_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link2_1_0,n_d4_r3_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link2_1_0 q := by unfold n_d4_r3_link2_1_0; positivity
  have hd:0<d_d4_r3_link2_1_0 q := by unfold d_d4_r3_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link2_1_1 (q:ℝ):ℝ := 57930400778483 + 3534082963860*(q-99) + 89832258961*(q-99)^2 + 1217821894*(q-99)^3 + 9286572*(q-99)^4 + 37768*(q-99)^5 + 64*(q-99)^6
private def d_d4_r3_link2_1_1 (q:ℝ):ℝ := 2937645919504692 + 208164213749448*(q-99) + 6321722859144*(q-99)^2 + 106657616736*(q-99)^3 + 1079690036*(q-99)^4 + 6557784*(q-99)^5 + 22128*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_link2_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c2 q 4) - lowerS q (r3c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link2_1_1 q*(upperS q (r3c2 q 4) - lowerS q (r3c3 q 4))=n_d4_r3_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link2_1_1,n_d4_r3_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link2_1_1 q := by unfold n_d4_r3_link2_1_1; positivity
  have hd:0<d_d4_r3_link2_1_1 q := by unfold d_d4_r3_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link3_0_0 (q:ℝ):ℝ := 36216027708599 + 2210619261193*(q-99) + 56208956941*(q-99)^2 + 762057471*(q-99)^3 + 5810138*(q-99)^4 + 23620*(q-99)^5 + 40*(q-99)^6
private def d_d4_r3_link3_0_0 (q:ℝ):ℝ := 290826946030964508 + 23545903080700044*(q-99) + 834014776804704*(q-99)^2 + 16880826916008*(q-99)^3 + 213546930300*(q-99)^4 + 1728910652*(q-99)^5 + 8748456*(q-99)^6 + 25296*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_link3_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c3 q 4) - lowerV q (r3c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link3_0_0 q*(upperV q (r3c3 q 4) - lowerV q (r3c4 q 4))=n_d4_r3_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link3_0_0,n_d4_r3_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link3_0_0 q := by unfold n_d4_r3_link3_0_0; positivity
  have hd:0<d_d4_r3_link3_0_0 q := by unfold d_d4_r3_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link3_0_1 (q:ℝ):ℝ := 283578382535797900 + 23031307827248974*(q-99) + 818357929304210*(q-99)^2 + 16616177008053*(q-99)^3 + 210862873552*(q-99)^4 + 1712577724*(q-99)^5 + 8693240*(q-99)^6 + 25216*(q-99)^7 + 32*(q-99)^8
private def d_d4_r3_link3_0_1 (q:ℝ):ℝ := 145413473015482254 + 11772951540350022*(q-99) + 417007388402352*(q-99)^2 + 8440413458004*(q-99)^3 + 106773465150*(q-99)^4 + 864455326*(q-99)^5 + 4374228*(q-99)^6 + 12648*(q-99)^7 + 16*(q-99)^8
theorem d4_r3_link3_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c3 q 4) - lowerV q (r3c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link3_0_1 q*(upperS q (r3c3 q 4) - lowerV q (r3c4 q 4))=n_d4_r3_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link3_0_1,n_d4_r3_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link3_0_1 q := by unfold n_d4_r3_link3_0_1; positivity
  have hd:0<d_d4_r3_link3_0_1 q := by unfold d_d4_r3_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link3_1_0 (q:ℝ):ℝ := 224114045861 + 11367262752*(q-99) + 230551023*(q-99)^2 + 2337298*(q-99)^3 + 11844*(q-99)^4 + 24*(q-99)^5
private def d_d4_r3_link3_1_0 (q:ℝ):ℝ := 1468822959752346 + 104082106874724*(q-99) + 3160861429572*(q-99)^2 + 53328808368*(q-99)^3 + 539845018*(q-99)^4 + 3278892*(q-99)^5 + 11064*(q-99)^6 + 16*(q-99)^7
theorem d4_r3_link3_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c3 q 4) - lowerS q (r3c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link3_1_0 q*(upperV q (r3c3 q 4) - lowerS q (r3c4 q 4))=n_d4_r3_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link3_1_0,n_d4_r3_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link3_1_0 q := by unfold n_d4_r3_link3_1_0; positivity
  have hd:0<d_d4_r3_link3_1_0 q := by unfold d_d4_r3_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link3_1_1 (q:ℝ):ℝ := 5728938622474421 + 407415811705848*(q-99) + 12417295167411*(q-99)^2 + 210254754326*(q-99)^3 + 2136082852*(q-99)^4 + 13020984*(q-99)^5 + 44096*(q-99)^6 + 64*(q-99)^7
private def d_d4_r3_link3_1_1 (q:ℝ):ℝ := 2937645919504692 + 208164213749448*(q-99) + 6321722859144*(q-99)^2 + 106657616736*(q-99)^3 + 1079690036*(q-99)^4 + 6557784*(q-99)^5 + 22128*(q-99)^6 + 32*(q-99)^7
theorem d4_r3_link3_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c3 q 4) - lowerS q (r3c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link3_1_1 q*(upperS q (r3c3 q 4) - lowerS q (r3c4 q 4))=n_d4_r3_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link3_1_1,n_d4_r3_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link3_1_1 q := by unfold n_d4_r3_link3_1_1; positivity
  have hd:0<d_d4_r3_link3_1_1 q := by unfold d_d4_r3_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link4_0_0 (q:ℝ):ℝ := 7014368584180 + 430573101442*(q-99) + 11008571456*(q-99)^2 + 150056973*(q-99)^3 + 1150142*(q-99)^4 + 4700*(q-99)^5 + 8*(q-99)^6
private def d_d4_r3_link4_0_0 (q:ℝ):ℝ := 72706736507741127 + 5886475770175011*(q-99) + 208503694201176*(q-99)^2 + 4220206729002*(q-99)^3 + 53386732575*(q-99)^4 + 432227663*(q-99)^5 + 2187114*(q-99)^6 + 6324*(q-99)^7 + 8*(q-99)^8
theorem d4_r3_link4_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c4 q 4) - lowerV q (r3c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link4_0_0 q*(upperV q (r3c4 q 4) - lowerV q (r3c5 q 4))=n_d4_r3_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link4_0_0,n_d4_r3_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link4_0_0 q := by unfold n_d4_r3_link4_0_0; positivity
  have hd:0<d_d4_r3_link4_0_0 q := by unfold d_d4_r3_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link4_0_1 (q:ℝ):ℝ := 5719831041340649 + 406880674987327*(q-99) + 12404197607439*(q-99)^2 + 210083833817*(q-99)^3 + 2134828542*(q-99)^4 + 13016076*(q-99)^5 + 44088*(q-99)^6 + 64*(q-99)^7
private def d_d4_r3_link4_0_1 (q:ℝ):ℝ := 290826946030964508 + 23545903080700044*(q-99) + 834014776804704*(q-99)^2 + 16880826916008*(q-99)^3 + 213546930300*(q-99)^4 + 1728910652*(q-99)^5 + 8748456*(q-99)^6 + 25296*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_link4_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c4 q 4) - lowerV q (r3c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link4_0_1 q*(upperS q (r3c4 q 4) - lowerV q (r3c5 q 4))=n_d4_r3_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link4_0_1,n_d4_r3_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link4_0_1 q := by unfold n_d4_r3_link4_0_1; positivity
  have hd:0<d_d4_r3_link4_0_1 q := by unfold d_d4_r3_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link4_1_0 (q:ℝ):ℝ := 6842565805583 + 422863582165*(q-99) + 10872361941*(q-99)^2 + 148878427*(q-99)^3 + 1145186*(q-99)^4 + 4692*(q-99)^5 + 8*(q-99)^6
private def d_d4_r3_link4_1_0 (q:ℝ):ℝ := 290826946030964508 + 23545903080700044*(q-99) + 834014776804704*(q-99)^2 + 16880826916008*(q-99)^3 + 213546930300*(q-99)^4 + 1728910652*(q-99)^5 + 8748456*(q-99)^6 + 25296*(q-99)^7 + 32*(q-99)^8
theorem d4_r3_link4_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c4 q 4) - lowerS q (r3c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link4_1_0 q*(upperV q (r3c4 q 4) - lowerS q (r3c5 q 4))=n_d4_r3_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link4_1_0,n_d4_r3_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link4_1_0 q := by unfold n_d4_r3_link4_1_0; positivity
  have hd:0<d_d4_r3_link4_1_0 q := by unfold d_d4_r3_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link4_1_1 (q:ℝ):ℝ := 14390444779822 + 878837037991*(q-99) + 22362847302*(q-99)^2 + 303487614*(q-99)^3 + 2316724*(q-99)^4 + 9432*(q-99)^5 + 16*(q-99)^6
private def d_d4_r3_link4_1_1 (q:ℝ):ℝ := 734411479876173 + 52041053437362*(q-99) + 1580430714786*(q-99)^2 + 26664404184*(q-99)^3 + 269922509*(q-99)^4 + 1639446*(q-99)^5 + 5532*(q-99)^6 + 8*(q-99)^7
theorem d4_r3_link4_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c4 q 4) - lowerS q (r3c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link4_1_1 q*(upperS q (r3c4 q 4) - lowerS q (r3c5 q 4))=n_d4_r3_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link4_1_1,n_d4_r3_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link4_1_1 q := by unfold n_d4_r3_link4_1_1; positivity
  have hd:0<d_d4_r3_link4_1_1 q := by unfold d_d4_r3_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link5_0_0 (q:ℝ):ℝ := 83687761775290 + 5216841533530*(q-99) + 135384602058*(q-99)^2 + 1872310629*(q-99)^3 + 14553810*(q-99)^4 + 60292*(q-99)^5 + 104*(q-99)^6
private def d_d4_r3_link5_0_0 (q:ℝ):ℝ := 945187574600634651 + 76524185012275143*(q-99) + 2710548024615288*(q-99)^2 + 54862687477026*(q-99)^3 + 694027523475*(q-99)^4 + 5618959619*(q-99)^5 + 28432482*(q-99)^6 + 82212*(q-99)^7 + 104*(q-99)^8
theorem d4_r3_link5_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c5 q 4) - lowerV q (r3c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link5_0_0 q*(upperV q (r3c5 q 4) - lowerV q (r3c6 q 4))=n_d4_r3_link5_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link5_0_0,n_d4_r3_link5_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link5_0_0 q := by unfold n_d4_r3_link5_0_0; positivity
  have hd:0<d_d4_r3_link5_0_0 q := by unfold d_d4_r3_link5_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link5_0_1 (q:ℝ):ℝ := 74709662422891445 + 5311167163521751*(q-99) + 161813037324227*(q-99)^2 + 2738747447113*(q-99)^3 + 27811823278*(q-99)^4 + 169451820*(q-99)^5 + 573560*(q-99)^6 + 832*(q-99)^7
private def d_d4_r3_link5_0_1 (q:ℝ):ℝ := 3780750298402538604 + 306096740049100572*(q-99) + 10842192098461152*(q-99)^2 + 219450749908104*(q-99)^3 + 2776110093900*(q-99)^4 + 22475838476*(q-99)^5 + 113729928*(q-99)^6 + 328848*(q-99)^7 + 416*(q-99)^8
theorem d4_r3_link5_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c5 q 4) - lowerV q (r3c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link5_0_1 q*(upperS q (r3c5 q 4) - lowerV q (r3c6 q 4))=n_d4_r3_link5_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link5_0_1,n_d4_r3_link5_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link5_0_1 q := by unfold n_d4_r3_link5_0_1; positivity
  have hd:0<d_d4_r3_link5_0_1 q := by unfold d_d4_r3_link5_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link5_1_0 (q:ℝ):ℝ := 74520683160341939 + 5299645447241677*(q-99) + 161520349377481*(q-99)^2 + 2734782046011*(q-99)^3 + 27781603738*(q-99)^4 + 169328996*(q-99)^5 + 573352*(q-99)^6 + 832*(q-99)^7
private def d_d4_r3_link5_1_0 (q:ℝ):ℝ := 3780750298402538604 + 306096740049100572*(q-99) + 10842192098461152*(q-99)^2 + 219450749908104*(q-99)^3 + 2776110093900*(q-99)^4 + 22475838476*(q-99)^5 + 113729928*(q-99)^6 + 328848*(q-99)^7 + 416*(q-99)^8
theorem d4_r3_link5_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c5 q 4) - lowerS q (r3c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link5_1_0 q*(upperV q (r3c5 q 4) - lowerS q (r3c6 q 4))=n_d4_r3_link5_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link5_1_0,n_d4_r3_link5_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link5_1_0 q := by unfold n_d4_r3_link5_1_0; positivity
  have hd:0<d_d4_r3_link5_1_0 q := by unfold d_d4_r3_link5_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link5_1_1 (q:ℝ):ℝ := 375998976101344 + 22944316515717*(q-99) + 583370157148*(q-99)^2 + 7910504096*(q-99)^3 + 60336352*(q-99)^4 + 245440*(q-99)^5 + 416*(q-99)^6
private def d_d4_r3_link5_1_1 (q:ℝ):ℝ := 9547349238390249 + 676533694685706*(q-99) + 20545599292218*(q-99)^2 + 346637254392*(q-99)^3 + 3508992617*(q-99)^4 + 21312798*(q-99)^5 + 71916*(q-99)^6 + 104*(q-99)^7
theorem d4_r3_link5_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c5 q 4) - lowerS q (r3c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link5_1_1 q*(upperS q (r3c5 q 4) - lowerS q (r3c6 q 4))=n_d4_r3_link5_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link5_1_1,n_d4_r3_link5_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link5_1_1 q := by unfold n_d4_r3_link5_1_1; positivity
  have hd:0<d_d4_r3_link5_1_1 q := by unfold d_d4_r3_link5_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link6_0_0 (q:ℝ):ℝ := 202354460908901 + 13184507497627*(q-99) + 356214670987*(q-99)^2 + 5111279021*(q-99)^3 + 41101486*(q-99)^4 + 175692*(q-99)^5 + 312*(q-99)^6
private def d_d4_r3_link6_0_0 (q:ℝ):ℝ := 3780750298402538604 + 306096740049100572*(q-99) + 10842192098461152*(q-99)^2 + 219450749908104*(q-99)^3 + 2776110093900*(q-99)^4 + 22475838476*(q-99)^5 + 113729928*(q-99)^6 + 328848*(q-99)^7 + 416*(q-99)^8
theorem d4_r3_link6_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c6 q 4) - lowerV q (r3c7 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link6_0_0 q*(upperV q (r3c6 q 4) - lowerV q (r3c7 q 4))=n_d4_r3_link6_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link6_0_0,n_d4_r3_link6_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link6_0_0 q := by unfold n_d4_r3_link6_0_0; positivity
  have hd:0<d_d4_r3_link6_0_0 q := by unfold d_d4_r3_link6_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link6_0_1 (q:ℝ):ℝ := 583534911887 + 33568582056*(q-99) + 760911329*(q-99)^2 + 8521790*(q-99)^3 + 47260*(q-99)^4 + 104*(q-99)^5
private def d_d4_r3_link6_0_1 (q:ℝ):ℝ := 19094698476780498 + 1353067389371412*(q-99) + 41091198584436*(q-99)^2 + 693274508784*(q-99)^3 + 7017985234*(q-99)^4 + 42625596*(q-99)^5 + 143832*(q-99)^6 + 208*(q-99)^7
theorem d4_r3_link6_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c6 q 4) - lowerV q (r3c7 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link6_0_1 q*(upperS q (r3c6 q 4) - lowerV q (r3c7 q 4))=n_d4_r3_link6_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link6_0_1,n_d4_r3_link6_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link6_0_1 q := by unfold n_d4_r3_link6_0_1; positivity
  have hd:0<d_d4_r3_link6_0_1 q := by unfold d_d4_r3_link6_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link6_1_0 (q:ℝ):ℝ := 3667579361152225312 + 298063736254737244*(q-99) + 10597819663168052*(q-99)^2 + 215320637751559*(q-99)^3 + 2734227793042*(q-99)^4 + 22221003992*(q-99)^5 + 112868496*(q-99)^6 + 327600*(q-99)^7 + 416*(q-99)^8
private def d_d4_r3_link6_1_0 (q:ℝ):ℝ := 1890375149201269302 + 153048370024550286*(q-99) + 5421096049230576*(q-99)^2 + 109725374954052*(q-99)^3 + 1388055046950*(q-99)^4 + 11237919238*(q-99)^5 + 56864964*(q-99)^6 + 164424*(q-99)^7 + 208*(q-99)^8
theorem d4_r3_link6_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c6 q 4) - lowerS q (r3c7 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link6_1_0 q*(upperV q (r3c6 q 4) - lowerS q (r3c7 q 4))=n_d4_r3_link6_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link6_1_0,n_d4_r3_link6_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link6_1_0 q := by unfold n_d4_r3_link6_1_0; positivity
  have hd:0<d_d4_r3_link6_1_0 q := by unfold d_d4_r3_link6_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link6_1_1 (q:ℝ):ℝ := 74091635431879751 + 5273035012314828*(q-99) + 160832988858157*(q-99)^2 + 2725317015182*(q-99)^3 + 27708321924*(q-99)^4 + 169026520*(q-99)^5 + 572832*(q-99)^6 + 832*(q-99)^7
private def d_d4_r3_link6_1_1 (q:ℝ):ℝ := 38189396953560996 + 2706134778742824*(q-99) + 82182397168872*(q-99)^2 + 1386549017568*(q-99)^3 + 14035970468*(q-99)^4 + 85251192*(q-99)^5 + 287664*(q-99)^6 + 416*(q-99)^7
theorem d4_r3_link6_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c6 q 4) - lowerS q (r3c7 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link6_1_1 q*(upperS q (r3c6 q 4) - lowerS q (r3c7 q 4))=n_d4_r3_link6_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link6_1_1,n_d4_r3_link6_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link6_1_1 q := by unfold n_d4_r3_link6_1_1; positivity
  have hd:0<d_d4_r3_link6_1_1 q := by unfold d_d4_r3_link6_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link7_0_0 (q:ℝ):ℝ := 374333910912647 + 22867029278020*(q-99) + 581946532289*(q-99)^2 + 7897517506*(q-99)^3 + 60277812*(q-99)^4 + 245336*(q-99)^5 + 416*(q-99)^6
private def d_d4_r3_link7_0_0 (q:ℝ):ℝ := 38189396953560996 + 2706134778742824*(q-99) + 82182397168872*(q-99)^2 + 1386549017568*(q-99)^3 + 14035970468*(q-99)^4 + 85251192*(q-99)^5 + 287664*(q-99)^6 + 416*(q-99)^7
theorem d4_r3_link7_0_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c7 q 4) - lowerV q (r3c8 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link7_0_0 q*(upperV q (r3c7 q 4) - lowerV q (r3c8 q 4))=n_d4_r3_link7_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link7_0_0,n_d4_r3_link7_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link7_0_0 q := by unfold n_d4_r3_link7_0_0; positivity
  have hd:0<d_d4_r3_link7_0_0 q := by unfold d_d4_r3_link7_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link7_0_1 (q:ℝ):ℝ := 1934258150213 + 98171012665*(q-99) + 1992582712*(q-99)^2 + 20217384*(q-99)^3 + 102544*(q-99)^4 + 208*(q-99)^5
private def d_d4_r3_link7_0_1 (q:ℝ):ℝ := 192875742189702 + 11719107547290*(q-99) + 296687788254*(q-99)^2 + 4005926470*(q-99)^3 + 30424836*(q-99)^4 + 123240*(q-99)^5 + 208*(q-99)^6
theorem d4_r3_link7_0_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c7 q 4) - lowerV q (r3c8 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link7_0_1 q*(upperS q (r3c7 q 4) - lowerV q (r3c8 q 4))=n_d4_r3_link7_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link7_0_1,n_d4_r3_link7_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link7_0_1 q := by unfold n_d4_r3_link7_0_1; positivity
  have hd:0<d_d4_r3_link7_0_1 q := by unfold d_d4_r3_link7_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link7_1_0 (q:ℝ):ℝ := 7344781613121749768 + 596807829172166942*(q-99) + 21216262313595497*(q-99)^2 + 430988696032760*(q-99)^3 + 5471968542609*(q-99)^4 + 44463328806*(q-99)^5 + 225808908*(q-99)^6 + 655304*(q-99)^7 + 832*(q-99)^8
private def d_d4_r3_link7_1_0 (q:ℝ):ℝ := 38189396953560996 + 2706134778742824*(q-99) + 82182397168872*(q-99)^2 + 1386549017568*(q-99)^3 + 14035970468*(q-99)^4 + 85251192*(q-99)^5 + 287664*(q-99)^6 + 416*(q-99)^7
theorem d4_r3_link7_1_0 {q:ℝ} (hq:99≤q) : 0 < upperV q (r3c7 q 4) - lowerS q (r3c8 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link7_1_0 q*(upperV q (r3c7 q 4) - lowerS q (r3c8 q 4))=n_d4_r3_link7_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link7_1_0,n_d4_r3_link7_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link7_1_0 q := by unfold n_d4_r3_link7_1_0; positivity
  have hd:0<d_d4_r3_link7_1_0 q := by unfold d_d4_r3_link7_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r3_link7_1_1 (q:ℝ):ℝ := 74189800629541205 + 5278974423132887*(q-99) + 160982796134673*(q-99)^2 + 2727333238263*(q-99)^3 + 27723593586*(q-99)^4 + 169088244*(q-99)^5 + 572936*(q-99)^6 + 832*(q-99)^7
private def d_d4_r3_link7_1_1 (q:ℝ):ℝ := 385751484379404 + 23438215094580*(q-99) + 593375576508*(q-99)^2 + 8011852940*(q-99)^3 + 60849672*(q-99)^4 + 246480*(q-99)^5 + 416*(q-99)^6
theorem d4_r3_link7_1_1 {q:ℝ} (hq:99≤q) : 0 < upperS q (r3c7 q 4) - lowerS q (r3c8 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-99 := by linarith
  have he:d_d4_r3_link7_1_1 q*(upperS q (r3c7 q 4) - lowerS q (r3c8 q 4))=n_d4_r3_link7_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,d_d4_r3_link7_1_1,n_d4_r3_link7_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r3_link7_1_1 q := by unfold n_d4_r3_link7_1_1; positivity
  have hd:0<d_d4_r3_link7_1_1 q := by unfold d_d4_r3_link7_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d4_r3_start_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_start_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_finish_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_finish_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link4_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link5_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link5_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link5_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link5_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link6_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link6_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link6_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link6_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link7_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link7_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link7_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r3_link7_1_1
