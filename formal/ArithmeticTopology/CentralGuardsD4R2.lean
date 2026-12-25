import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d4_r2_start_0 (q:ℝ):ℝ := 1913976969988438 + 138401763423472*(q-98) + 4288900588830*(q-98)^2 + 73833730616*(q-98)^3 + 762592641*(q-98)^4 + 4725634*(q-98)^5 + 16268*(q-98)^6 + 24*(q-98)^7
private def d_d4_r2_start_0 (q:ℝ):ℝ := 265362690882744000 + 21731833957579200*(q-98) + 778628256325920*(q-98)^2 + 15941350222784*(q-98)^3 + 203985488844*(q-98)^4 + 1670523652*(q-98)^5 + 8550376*(q-98)^6 + 25008*(q-98)^7 + 32*(q-98)^8
theorem d4_r2_start_0 {q:ℝ} (hq:98≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)))=n_d4_r2_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_start_0,n_d4_r2_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_start_0 q := by unfold n_d4_r2_start_0; positivity
  have hd:0<d_d4_r2_start_0 q := by unfold d_d4_r2_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_start_1 (q:ℝ):ℝ := 642475276875206 + 46410620177392*(q-98) + 1436751410686*(q-98)^2 + 24708923266*(q-98)^3 + 254951759*(q-98)^4 + 1578318*(q-98)^5 + 5428*(q-98)^6 + 8*(q-98)^7
private def d_d4_r2_start_1 (q:ℝ):ℝ := 2707782560028000 + 194122973444400*(q-98) + 5964339621240*(q-98)^2 + 101806230628*(q-98)^3 + 1042645492*(q-98)^4 + 6406920*(q-98)^5 + 21872*(q-98)^6 + 32*(q-98)^7
theorem d4_r2_start_1 {q:ℝ} (hq:98≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)))=n_d4_r2_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_start_1,n_d4_r2_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_start_1 q := by unfold n_d4_r2_start_1; positivity
  have hd:0<d_d4_r2_start_1 q := by unfold d_d4_r2_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_finish_0 (q:ℝ):ℝ := 59905573113946814 + 4311891694423016*(q-98) + 133011430665750*(q-98)^2 + 2279475657230*(q-98)^3 + 23438492069*(q-98)^4 + 144601626*(q-98)^5 + 495612*(q-98)^6 + 728*(q-98)^7
private def d_d4_r2_finish_0 (q:ℝ):ℝ := 35201173280364000 + 2523598654777200*(q-98) + 77536415076120*(q-98)^2 + 1323480998164*(q-98)^3 + 13554391396*(q-98)^4 + 83289960*(q-98)^5 + 284336*(q-98)^6 + 416*(q-98)^7
theorem d4_r2_finish_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_finish_0 q*(upperV q (r2c6 q 4))=n_d4_r2_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_finish_0,n_d4_r2_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_finish_0 q := by unfold n_d4_r2_finish_0; positivity
  have hd:0<d_d4_r2_finish_0 q := by unfold d_d4_r2_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_finish_1 (q:ℝ):ℝ := 530533590034618 + 32705200806176*(q-98) + 840052333883*(q-98)^2 + 11507780848*(q-98)^3 + 88674040*(q-98)^4 + 364416*(q-98)^5 + 624*(q-98)^6
private def d_d4_r2_finish_1 (q:ℝ):ℝ := 359195645718000 + 22085744990400*(q-98) + 565823164140*(q-98)^2 + 7731202388*(q-98)^3 + 59420296*(q-98)^4 + 243568*(q-98)^5 + 416*(q-98)^6
theorem d4_r2_finish_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_finish_1 q*(upperS q (r2c6 q 4))=n_d4_r2_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_finish_1,n_d4_r2_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_finish_1 q := by unfold n_d4_r2_finish_1; positivity
  have hd:0<d_d4_r2_finish_1 q := by unfold d_d4_r2_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_first_0_0 (q:ℝ):ℝ := 6626060837327 + 410286721197*(q-98) + 10584976029*(q-98)^2 + 145637749*(q-98)^3 + 1127106*(q-98)^4 + 4652*(q-98)^5 + 8*(q-98)^6
private def d_d4_r2_first_0_0 (q:ℝ):ℝ := 683924461038000 + 48959113694400*(q-98) + 1502040725640*(q-98)^2 + 25600998248*(q-98)^3 + 261807979*(q-98)^4 + 1606422*(q-98)^5 + 5476*(q-98)^6 + 8*(q-98)^7
theorem d4_r2_first_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r2_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_first_0_0,n_d4_r2_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_first_0_0 q := by unfold n_d4_r2_first_0_0; positivity
  have hd:0<d_d4_r2_first_0_0 q := by unfold d_d4_r2_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_first_0_1 (q:ℝ):ℝ := 4703587453327058 + 337566261011988*(q-98) + 10382669274786*(q-98)^2 + 177412197000*(q-98)^3 + 1818888829*(q-98)^4 + 11188634*(q-98)^5 + 38236*(q-98)^6 + 56*(q-98)^7
private def d_d4_r2_first_0_1 (q:ℝ):ℝ := 2735697844152000 + 195836454777600*(q-98) + 6008162902560*(q-98)^2 + 102403992992*(q-98)^3 + 1047231916*(q-98)^4 + 6425688*(q-98)^5 + 21904*(q-98)^6 + 32*(q-98)^7
theorem d4_r2_first_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r2_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_first_0_1,n_d4_r2_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_first_0_1 q := by unfold n_d4_r2_first_0_1; positivity
  have hd:0<d_d4_r2_first_0_1 q := by unfold d_d4_r2_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_first_1_0 (q:ℝ):ℝ := 628240821061058 + 45539638051188*(q-98) + 1414546624806*(q-98)^2 + 24407024364*(q-98)^3 + 252643011*(q-98)^4 + 1568902*(q-98)^5 + 5412*(q-98)^6 + 8*(q-98)^7
private def d_d4_r2_first_1_0 (q:ℝ):ℝ := 2735697844152000 + 195836454777600*(q-98) + 6008162902560*(q-98)^2 + 102403992992*(q-98)^3 + 1047231916*(q-98)^4 + 6425688*(q-98)^5 + 21904*(q-98)^6 + 32*(q-98)^7
theorem d4_r2_first_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r2_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_first_1_0,n_d4_r2_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_first_1_0 q := by unfold n_d4_r2_first_1_0; positivity
  have hd:0<d_d4_r2_first_1_0 q := by unfold d_d4_r2_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_first_1_1 (q:ℝ):ℝ := 13533989875099 + 835022430301*(q-98) + 21466291516*(q-98)^2 + 294315062*(q-98)^3 + 2269804*(q-98)^4 + 9336*(q-98)^5 + 16*(q-98)^6
private def d_d4_r2_first_1_1 (q:ℝ):ℝ := 6978821031000 + 428370333300*(q-98) + 10955820330*(q-98)^2 + 149440591*(q-98)^3 + 1146606*(q-98)^4 + 4692*(q-98)^5 + 8*(q-98)^6
theorem d4_r2_first_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r2_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_first_1_1,n_d4_r2_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_first_1_1 q := by unfold n_d4_r2_first_1_1; positivity
  have hd:0<d_d4_r2_first_1_1 q := by unfold d_d4_r2_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_last_0_0 (q:ℝ):ℝ := 6626060837327 + 410286721197*(q-98) + 10584976029*(q-98)^2 + 145637749*(q-98)^3 + 1127106*(q-98)^4 + 4652*(q-98)^5 + 8*(q-98)^6
private def d_d4_r2_last_0_0 (q:ℝ):ℝ := 683924461038000 + 48959113694400*(q-98) + 1502040725640*(q-98)^2 + 25600998248*(q-98)^3 + 261807979*(q-98)^4 + 1606422*(q-98)^5 + 5476*(q-98)^6 + 8*(q-98)^7
theorem d4_r2_last_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r2c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_last_0_0 q*(upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r2c0 q 4))=n_d4_r2_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_last_0_0,n_d4_r2_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_last_0_0 q := by unfold n_d4_r2_last_0_0; positivity
  have hd:0<d_d4_r2_last_0_0 q := by unfold d_d4_r2_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_last_0_1 (q:ℝ):ℝ := 5311457007619058 + 381849745721088*(q-98) + 11764942033146*(q-98)^2 + 201376984967*(q-98)^3 + 2068123222*(q-98)^4 + 12743524*(q-98)^5 + 43624*(q-98)^6 + 64*(q-98)^7
private def d_d4_r2_last_0_1 (q:ℝ):ℝ := 2735697844152000 + 195836454777600*(q-98) + 6008162902560*(q-98)^2 + 102403992992*(q-98)^3 + 1047231916*(q-98)^4 + 6425688*(q-98)^5 + 21904*(q-98)^6 + 32*(q-98)^7
theorem d4_r2_last_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r2c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_last_0_1 q*(upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r2c0 q 4))=n_d4_r2_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_last_0_1,n_d4_r2_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_last_0_1 q := by unfold n_d4_r2_last_0_1; positivity
  have hd:0<d_d4_r2_last_0_1 q := by unfold d_d4_r2_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_last_1_0 (q:ℝ):ℝ := 20371266769058 + 1256153342088*(q-98) + 32273866446*(q-98)^2 + 442236397*(q-98)^3 + 3408618*(q-98)^4 + 14012*(q-98)^5 + 24*(q-98)^6
private def d_d4_r2_last_1_0 (q:ℝ):ℝ := 2735697844152000 + 195836454777600*(q-98) + 6008162902560*(q-98)^2 + 102403992992*(q-98)^3 + 1047231916*(q-98)^4 + 6425688*(q-98)^5 + 21904*(q-98)^6 + 32*(q-98)^7
theorem d4_r2_last_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r2c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_last_1_0 q*(upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r2c0 q 4))=n_d4_r2_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_last_1_0,n_d4_r2_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_last_1_0 q := by unfold n_d4_r2_last_1_0; positivity
  have hd:0<d_d4_r2_last_1_0 q := by unfold d_d4_r2_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_last_1_1 (q:ℝ):ℝ := 13533989875099 + 835022430301*(q-98) + 21466291516*(q-98)^2 + 294315062*(q-98)^3 + 2269804*(q-98)^4 + 9336*(q-98)^5 + 16*(q-98)^6
private def d_d4_r2_last_1_1 (q:ℝ):ℝ := 6978821031000 + 428370333300*(q-98) + 10955820330*(q-98)^2 + 149440591*(q-98)^3 + 1146606*(q-98)^4 + 4692*(q-98)^5 + 8*(q-98)^6
theorem d4_r2_last_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r2c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_last_1_1 q*(upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r2c0 q 4))=n_d4_r2_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_last_1_1,n_d4_r2_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_last_1_1 q := by unfold n_d4_r2_last_1_1; positivity
  have hd:0<d_d4_r2_last_1_1 q := by unfold d_d4_r2_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link0_0_0 (q:ℝ):ℝ := 20245643990434 + 1251012666632*(q-98) + 32194980366*(q-98)^2 + 441698381*(q-98)^3 + 3407242*(q-98)^4 + 14012*(q-98)^5 + 24*(q-98)^6
private def d_d4_r2_link0_0_0 (q:ℝ):ℝ := 268098388726896000 + 21927670412356800*(q-98) + 784636419228480*(q-98)^2 + 16043754215776*(q-98)^3 + 205032720760*(q-98)^4 + 1676949340*(q-98)^5 + 8572280*(q-98)^6 + 25040*(q-98)^7 + 32*(q-98)^8
theorem d4_r2_link0_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c0 q 4) - lowerV q (r2c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link0_0_0 q*(upperV q (r2c0 q 4) - lowerV q (r2c1 q 4))=n_d4_r2_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link0_0_0,n_d4_r2_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link0_0_0 q := by unfold n_d4_r2_link0_0_0; positivity
  have hd:0<d_d4_r2_link0_0_0 q := by unfold d_d4_r2_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link0_0_1 (q:ℝ):ℝ := 520653399102453934 + 42740769436338182*(q-98) + 1535020142082846*(q-98)^2 + 31502704587197*(q-98)^3 + 404074736909*(q-98)^4 + 3317077498*(q-98)^5 + 17018828*(q-98)^6 + 49896*(q-98)^7 + 64*(q-98)^8
private def d_d4_r2_link0_0_1 (q:ℝ):ℝ := 268098388726896000 + 21927670412356800*(q-98) + 784636419228480*(q-98)^2 + 16043754215776*(q-98)^3 + 205032720760*(q-98)^4 + 1676949340*(q-98)^5 + 8572280*(q-98)^6 + 25040*(q-98)^7 + 32*(q-98)^8
theorem d4_r2_link0_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c0 q 4) - lowerV q (r2c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link0_0_1 q*(upperS q (r2c0 q 4) - lowerV q (r2c1 q 4))=n_d4_r2_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link0_0_1,n_d4_r2_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link0_0_1 q := by unfold n_d4_r2_link0_0_1; positivity
  have hd:0<d_d4_r2_link0_0_1 q := by unfold d_d4_r2_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link0_1_0 (q:ℝ):ℝ := 72003405154 + 3683736294*(q-98) + 75313623*(q-98)^2 + 769166*(q-98)^3 + 3924*(q-98)^4 + 8*(q-98)^5
private def d_d4_r2_link0_1_0 (q:ℝ):ℝ := 1367848922076000 + 97918227388800*(q-98) + 3004081451280*(q-98)^2 + 51201996496*(q-98)^3 + 523615958*(q-98)^4 + 3212844*(q-98)^5 + 10952*(q-98)^6 + 16*(q-98)^7
theorem d4_r2_link0_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c0 q 4) - lowerS q (r2c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link0_1_0 q*(upperV q (r2c0 q 4) - lowerS q (r2c1 q 4))=n_d4_r2_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link0_1_0,n_d4_r2_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link0_1_0 q := by unfold n_d4_r2_link0_1_0; positivity
  have hd:0<d_d4_r2_link0_1_0 q := by unfold d_d4_r2_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link0_1_1 (q:ℝ):ℝ := 5312727205366058 + 381914869769688*(q-98) + 11766277615056*(q-98)^2 + 201390680179*(q-98)^3 + 2068193438*(q-98)^4 + 12743668*(q-98)^5 + 43624*(q-98)^6 + 64*(q-98)^7
private def d_d4_r2_link0_1_1 (q:ℝ):ℝ := 2735697844152000 + 195836454777600*(q-98) + 6008162902560*(q-98)^2 + 102403992992*(q-98)^3 + 1047231916*(q-98)^4 + 6425688*(q-98)^5 + 21904*(q-98)^6 + 32*(q-98)^7
theorem d4_r2_link0_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c0 q 4) - lowerS q (r2c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link0_1_1 q*(upperS q (r2c0 q 4) - lowerS q (r2c1 q 4))=n_d4_r2_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link0_1_1,n_d4_r2_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link0_1_1 q := by unfold n_d4_r2_link0_1_1; positivity
  have hd:0<d_d4_r2_link0_1_1 q := by unfold d_d4_r2_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link1_0_0 (q:ℝ):ℝ := 78604447026811 + 4951631346897*(q-98) + 129854391671*(q-98)^2 + 1814696229*(q-98)^3 + 14253910*(q-98)^4 + 59668*(q-98)^5 + 104*(q-98)^6
private def d_d4_r2_link1_0_0 (q:ℝ):ℝ := 871319763362412000 + 71264928840159600*(q-98) + 2550068362492560*(q-98)^2 + 52142201201272*(q-98)^3 + 666356342470*(q-98)^4 + 5450085355*(q-98)^5 + 27859910*(q-98)^6 + 81380*(q-98)^7 + 104*(q-98)^8
theorem d4_r2_link1_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c1 q 4) - lowerV q (r2c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link1_0_0 q*(upperV q (r2c1 q 4) - lowerV q (r2c2 q 4))=n_d4_r2_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link1_0_0,n_d4_r2_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link1_0_0 q := by unfold n_d4_r2_link1_0_0; positivity
  have hd:0<d_d4_r2_link1_0_0 q := by unfold d_d4_r2_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link1_0_1 (q:ℝ):ℝ := 69377999369331994 + 4984604055249888*(q-98) + 153479068408214*(q-98)^2 + 2625317628927*(q-98)^3 + 26943428310*(q-98)^4 + 165906148*(q-98)^5 + 567528*(q-98)^6 + 832*(q-98)^7
private def d_d4_r2_link1_0_1 (q:ℝ):ℝ := 3485279053449648000 + 285059715360638400*(q-98) + 10200273449970240*(q-98)^2 + 208568804805088*(q-98)^3 + 2665425369880*(q-98)^4 + 21800341420*(q-98)^5 + 111439640*(q-98)^6 + 325520*(q-98)^7 + 416*(q-98)^8
theorem d4_r2_link1_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c1 q 4) - lowerV q (r2c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link1_0_1 q*(upperS q (r2c1 q 4) - lowerV q (r2c2 q 4))=n_d4_r2_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link1_0_1,n_d4_r2_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link1_0_1 q := by unfold n_d4_r2_link1_0_1; positivity
  have hd:0<d_d4_r2_link1_0_1 q := by unfold d_d4_r2_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link1_1_0 (q:ℝ):ℝ := 69559448716137994 + 4995741683915688*(q-98) + 153763919736794*(q-98)^2 + 2629203084293*(q-98)^3 + 26973240066*(q-98)^4 + 166028140*(q-98)^5 + 567736*(q-98)^6 + 832*(q-98)^7
private def d_d4_r2_link1_1_0 (q:ℝ):ℝ := 3485279053449648000 + 285059715360638400*(q-98) + 10200273449970240*(q-98)^2 + 208568804805088*(q-98)^3 + 2665425369880*(q-98)^4 + 21800341420*(q-98)^5 + 111439640*(q-98)^6 + 325520*(q-98)^7 + 416*(q-98)^8
theorem d4_r2_link1_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c1 q 4) - lowerS q (r2c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link1_1_0 q*(upperV q (r2c1 q 4) - lowerS q (r2c2 q 4))=n_d4_r2_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link1_1_0,n_d4_r2_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link1_1_0 q := by unfold n_d4_r2_link1_1_0; positivity
  have hd:0<d_d4_r2_link1_1_0 q := by unfold d_d4_r2_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link1_1_1 (q:ℝ):ℝ := 353630179330007 + 21801067593005*(q-98) + 559998214812*(q-98)^2 + 7671604768*(q-98)^3 + 59115392*(q-98)^4 + 242944*(q-98)^5 + 416*(q-98)^6
private def d_d4_r2_link1_1_1 (q:ℝ):ℝ := 8891017993494000 + 636468478027200*(q-98) + 19526529433320*(q-98)^2 + 332812977224*(q-98)^3 + 3403503727*(q-98)^4 + 20883486*(q-98)^5 + 71188*(q-98)^6 + 104*(q-98)^7
theorem d4_r2_link1_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c1 q 4) - lowerS q (r2c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link1_1_1 q*(upperS q (r2c1 q 4) - lowerS q (r2c2 q 4))=n_d4_r2_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link1_1_1,n_d4_r2_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link1_1_1 q := by unfold n_d4_r2_link1_1_1; positivity
  have hd:0<d_d4_r2_link1_1_1 q := by unfold d_d4_r2_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link2_0_0 (q:ℝ):ℝ := 67775329304899 + 4396730172265*(q-98) + 118480981705*(q-98)^2 + 1698141929*(q-98)^3 + 13656698*(q-98)^4 + 58444*(q-98)^5 + 104*(q-98)^6
private def d_d4_r2_link2_0_0 (q:ℝ):ℝ := 871319763362412000 + 71264928840159600*(q-98) + 2550068362492560*(q-98)^2 + 52142201201272*(q-98)^3 + 666356342470*(q-98)^4 + 5450085355*(q-98)^5 + 27859910*(q-98)^6 + 81380*(q-98)^7 + 104*(q-98)^8
theorem d4_r2_link2_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c2 q 4) - lowerV q (r2c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link2_0_0 q*(upperV q (r2c2 q 4) - lowerV q (r2c3 q 4))=n_d4_r2_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link2_0_0,n_d4_r2_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link2_0_0 q := by unfold n_d4_r2_link2_0_0; positivity
  have hd:0<d_d4_r2_link2_0_0 q := by unfold d_d4_r2_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link2_0_1 (q:ℝ):ℝ := 9923274870346 + 1444375968160*(q-98) + 58214108530*(q-98)^2 + 1083022563*(q-98)^3 + 10517558*(q-98)^4 + 52036*(q-98)^5 + 104*(q-98)^6
private def d_d4_r2_link2_0_1 (q:ℝ):ℝ := 3485279053449648000 + 285059715360638400*(q-98) + 10200273449970240*(q-98)^2 + 208568804805088*(q-98)^3 + 2665425369880*(q-98)^4 + 21800341420*(q-98)^5 + 111439640*(q-98)^6 + 325520*(q-98)^7 + 416*(q-98)^8
theorem d4_r2_link2_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c2 q 4) - lowerV q (r2c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link2_0_1 q*(upperS q (r2c2 q 4) - lowerV q (r2c3 q 4))=n_d4_r2_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link2_0_1,n_d4_r2_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link2_0_1 q := by unfold n_d4_r2_link2_0_1; positivity
  have hd:0<d_d4_r2_link2_0_1 q := by unfold d_d4_r2_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link2_1_0 (q:ℝ):ℝ := 69156936599532346 + 4971436334226760*(q-98) + 153152602932790*(q-98)^2 + 2621005664705*(q-98)^3 + 26911430922*(q-98)^4 + 165779676*(q-98)^5 + 567320*(q-98)^6 + 832*(q-98)^7
private def d_d4_r2_link2_1_0 (q:ℝ):ℝ := 3485279053449648000 + 285059715360638400*(q-98) + 10200273449970240*(q-98)^2 + 208568804805088*(q-98)^3 + 2665425369880*(q-98)^4 + 21800341420*(q-98)^5 + 111439640*(q-98)^6 + 325520*(q-98)^7 + 416*(q-98)^8
theorem d4_r2_link2_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c2 q 4) - lowerS q (r2c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link2_1_0 q*(upperV q (r2c2 q 4) - lowerS q (r2c3 q 4))=n_d4_r2_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link2_1_0,n_d4_r2_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link2_1_0 q := by unfold n_d4_r2_link2_1_0; positivity
  have hd:0<d_d4_r2_link2_1_0 q := by unfold d_d4_r2_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link2_1_1 (q:ℝ):ℝ := 175754486115263 + 10847642461849*(q-98) + 278944702212*(q-98)^2 + 3825299262*(q-98)^3 + 29505420*(q-98)^4 + 121368*(q-98)^5 + 208*(q-98)^6
private def d_d4_r2_link2_1_1 (q:ℝ):ℝ := 8891017993494000 + 636468478027200*(q-98) + 19526529433320*(q-98)^2 + 332812977224*(q-98)^3 + 3403503727*(q-98)^4 + 20883486*(q-98)^5 + 71188*(q-98)^6 + 104*(q-98)^7
theorem d4_r2_link2_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c2 q 4) - lowerS q (r2c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link2_1_1 q*(upperS q (r2c2 q 4) - lowerS q (r2c3 q 4))=n_d4_r2_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link2_1_1,n_d4_r2_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link2_1_1 q := by unfold n_d4_r2_link2_1_1; positivity
  have hd:0<d_d4_r2_link2_1_1 q := by unfold d_d4_r2_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link3_0_0 (q:ℝ):ℝ := 369118920588346 + 23530120958560*(q-98) + 624037272670*(q-98)^2 + 8814224951*(q-98)^3 + 69937854*(q-98)^4 + 295604*(q-98)^5 + 520*(q-98)^6
private def d_d4_r2_link3_0_0 (q:ℝ):ℝ := 3485279053449648000 + 285059715360638400*(q-98) + 10200273449970240*(q-98)^2 + 208568804805088*(q-98)^3 + 2665425369880*(q-98)^4 + 21800341420*(q-98)^5 + 111439640*(q-98)^6 + 325520*(q-98)^7 + 416*(q-98)^8
theorem d4_r2_link3_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c3 q 4) - lowerV q (r2c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link3_0_0 q*(upperV q (r2c3 q 4) - lowerV q (r2c4 q 4))=n_d4_r2_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link3_0_0,n_d4_r2_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link3_0_0 q := by unfold n_d4_r2_link3_0_0; positivity
  have hd:0<d_d4_r2_link3_0_0 q := by unfold d_d4_r2_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link3_0_1 (q:ℝ):ℝ := 2383349612026 + 126054193898*(q-98) + 2663480769*(q-98)^2 + 28106738*(q-98)^3 + 148140*(q-98)^4 + 312*(q-98)^5
private def d_d4_r2_link3_0_1 (q:ℝ):ℝ := 17782035986988000 + 1272936956054400*(q-98) + 39053058866640*(q-98)^2 + 665625954448*(q-98)^3 + 6807007454*(q-98)^4 + 41766972*(q-98)^5 + 142376*(q-98)^6 + 208*(q-98)^7
theorem d4_r2_link3_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c3 q 4) - lowerV q (r2c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link3_0_1 q*(upperS q (r2c3 q 4) - lowerV q (r2c4 q 4))=n_d4_r2_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link3_0_1,n_d4_r2_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link3_0_1 q := by unfold n_d4_r2_link3_0_1; positivity
  have hd:0<d_d4_r2_link3_0_1 q := by unfold d_d4_r2_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link3_1_0 (q:ℝ):ℝ := 6786382149867601846 + 556910206584743110*(q-98) + 19994520408471550*(q-98)^2 + 410203857734007*(q-98)^3 + 5259804230979*(q-98)^4 + 43163887894*(q-98)^5 + 221387348*(q-98)^6 + 648856*(q-98)^7 + 832*(q-98)^8
private def d_d4_r2_link3_1_0 (q:ℝ):ℝ := 3485279053449648000 + 285059715360638400*(q-98) + 10200273449970240*(q-98)^2 + 208568804805088*(q-98)^3 + 2665425369880*(q-98)^4 + 21800341420*(q-98)^5 + 111439640*(q-98)^6 + 325520*(q-98)^7 + 416*(q-98)^8
theorem d4_r2_link3_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c3 q 4) - lowerS q (r2c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link3_1_0 q*(upperV q (r2c3 q 4) - lowerS q (r2c4 q 4))=n_d4_r2_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link3_1_0,n_d4_r2_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link3_1_0 q := by unfold n_d4_r2_link3_1_0; positivity
  have hd:0<d_d4_r2_link3_1_0 q := by unfold d_d4_r2_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link3_1_1 (q:ℝ):ℝ := 69249797627254802 + 4976187266915896*(q-98) + 153249829131648*(q-98)^2 + 2622000512853*(q-98)^3 + 26916520706*(q-98)^4 + 165790092*(q-98)^5 + 567320*(q-98)^6 + 832*(q-98)^7
private def d_d4_r2_link3_1_1 (q:ℝ):ℝ := 35564071973976000 + 2545873912108800*(q-98) + 78106117733280*(q-98)^2 + 1331251908896*(q-98)^3 + 13614014908*(q-98)^4 + 83533944*(q-98)^5 + 284752*(q-98)^6 + 416*(q-98)^7
theorem d4_r2_link3_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c3 q 4) - lowerS q (r2c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link3_1_1 q*(upperS q (r2c3 q 4) - lowerS q (r2c4 q 4))=n_d4_r2_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link3_1_1,n_d4_r2_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link3_1_1 q := by unfold n_d4_r2_link3_1_1; positivity
  have hd:0<d_d4_r2_link3_1_1 q := by unfold d_d4_r2_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link4_0_0 (q:ℝ):ℝ := 85955574685763 + 5326206214249*(q-98) + 137488911177*(q-98)^2 + 1892498665*(q-98)^3 + 14650346*(q-98)^4 + 60476*(q-98)^5 + 104*(q-98)^6
private def d_d4_r2_link4_0_0 (q:ℝ):ℝ := 8891017993494000 + 636468478027200*(q-98) + 19526529433320*(q-98)^2 + 332812977224*(q-98)^3 + 3403503727*(q-98)^4 + 20883486*(q-98)^5 + 71188*(q-98)^6 + 104*(q-98)^7
theorem d4_r2_link4_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c4 q 4) - lowerV q (r2c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link4_0_0 q*(upperV q (r2c4 q 4) - lowerV q (r2c5 q 4))=n_d4_r2_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link4_0_0,n_d4_r2_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link4_0_0 q := by unfold n_d4_r2_link4_0_0; positivity
  have hd:0<d_d4_r2_link4_0_0 q := by unfold d_d4_r2_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link4_0_1 (q:ℝ):ℝ := 82644256393802 + 5162280136096*(q-98) + 134245826418*(q-98)^2 + 1860449507*(q-98)^3 + 14492150*(q-98)^4 + 60164*(q-98)^5 + 104*(q-98)^6
private def d_d4_r2_link4_0_1 (q:ℝ):ℝ := 35564071973976000 + 2545873912108800*(q-98) + 78106117733280*(q-98)^2 + 1331251908896*(q-98)^3 + 13614014908*(q-98)^4 + 83533944*(q-98)^5 + 284752*(q-98)^6 + 416*(q-98)^7
theorem d4_r2_link4_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c4 q 4) - lowerV q (r2c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link4_0_1 q*(upperS q (r2c4 q 4) - lowerV q (r2c5 q 4))=n_d4_r2_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link4_0_1,n_d4_r2_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link4_0_1 q := by unfold n_d4_r2_link4_0_1; positivity
  have hd:0<d_d4_r2_link4_0_1 q := by unfold d_d4_r2_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link4_1_0 (q:ℝ):ℝ := 69229657581055802 + 4975154238394696*(q-98) + 153228634650678*(q-98)^2 + 2621783091649*(q-98)^3 + 26915405514*(q-98)^4 + 165787804*(q-98)^5 + 567320*(q-98)^6 + 832*(q-98)^7
private def d_d4_r2_link4_1_0 (q:ℝ):ℝ := 35564071973976000 + 2545873912108800*(q-98) + 78106117733280*(q-98)^2 + 1331251908896*(q-98)^3 + 13614014908*(q-98)^4 + 83533944*(q-98)^5 + 284752*(q-98)^6 + 416*(q-98)^7
theorem d4_r2_link4_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c4 q 4) - lowerS q (r2c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link4_1_0 q*(upperV q (r2c4 q 4) - lowerS q (r2c5 q 4))=n_d4_r2_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link4_1_0,n_d4_r2_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link4_1_0 q := by unfold n_d4_r2_link4_1_0; positivity
  have hd:0<d_d4_r2_link4_1_0 q := by unfold d_d4_r2_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link4_1_1 (q:ℝ):ℝ := 175939998823231 + 10855233924441*(q-98) + 279061196772*(q-98)^2 + 3826093774*(q-98)^3 + 29507452*(q-98)^4 + 121368*(q-98)^5 + 208*(q-98)^6
private def d_d4_r2_link4_1_1 (q:ℝ):ℝ := 90724673403000 + 5568814332900*(q-98) + 142425664290*(q-98)^2 + 1942727683*(q-98)^3 + 14905878*(q-98)^4 + 60996*(q-98)^5 + 104*(q-98)^6
theorem d4_r2_link4_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c4 q 4) - lowerS q (r2c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link4_1_1 q*(upperS q (r2c4 q 4) - lowerS q (r2c5 q 4))=n_d4_r2_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link4_1_1,n_d4_r2_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link4_1_1 q := by unfold n_d4_r2_link4_1_1; positivity
  have hd:0<d_d4_r2_link4_1_1 q := by unfold d_d4_r2_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link5_0_0 (q:ℝ):ℝ := 441839902111802 + 27248025126496*(q-98) + 700068990558*(q-98)^2 + 9591651895*(q-98)^3 + 73912446*(q-98)^4 + 303732*(q-98)^5 + 520*(q-98)^6
private def d_d4_r2_link5_0_0 (q:ℝ):ℝ := 35564071973976000 + 2545873912108800*(q-98) + 78106117733280*(q-98)^2 + 1331251908896*(q-98)^3 + 13614014908*(q-98)^4 + 83533944*(q-98)^5 + 284752*(q-98)^6 + 416*(q-98)^7
theorem d4_r2_link5_0_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c5 q 4) - lowerV q (r2c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link5_0_0 q*(upperV q (r2c5 q 4) - lowerV q (r2c6 q 4))=n_d4_r2_link5_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link5_0_0,n_d4_r2_link5_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link5_0_0 q := by unfold n_d4_r2_link5_0_0; positivity
  have hd:0<d_d4_r2_link5_0_0 q := by unfold d_d4_r2_link5_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link5_0_1 (q:ℝ):ℝ := 2754375027962 + 141237119082*(q-98) + 2896469889*(q-98)^2 + 29695762*(q-98)^3 + 152204*(q-98)^4 + 312*(q-98)^5
private def d_d4_r2_link5_0_1 (q:ℝ):ℝ := 181449346806000 + 11137628665800*(q-98) + 284851328580*(q-98)^2 + 3885455366*(q-98)^3 + 29811756*(q-98)^4 + 121992*(q-98)^5 + 208*(q-98)^6
theorem d4_r2_link5_0_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c5 q 4) - lowerV q (r2c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link5_0_1 q*(upperS q (r2c5 q 4) - lowerV q (r2c6 q 4))=n_d4_r2_link5_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link5_0_1,n_d4_r2_link5_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link5_0_1 q := by unfold n_d4_r2_link5_0_1; positivity
  have hd:0<d_d4_r2_link5_0_1 q := by unfold d_d4_r2_link5_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link5_1_0 (q:ℝ):ℝ := 6768854284208943302 + 555652125161522446*(q-98) + 19955828232651378*(q-98)^2 + 409542894661869*(q-98)^3 + 5253031009873*(q-98)^4 + 43122251042*(q-98)^5 + 221245180*(q-98)^6 + 648648*(q-98)^7 + 832*(q-98)^8
private def d_d4_r2_link5_1_0 (q:ℝ):ℝ := 35564071973976000 + 2545873912108800*(q-98) + 78106117733280*(q-98)^2 + 1331251908896*(q-98)^3 + 13614014908*(q-98)^4 + 83533944*(q-98)^5 + 284752*(q-98)^6 + 416*(q-98)^7
theorem d4_r2_link5_1_0 {q:ℝ} (hq:98≤q) : 0 < upperV q (r2c5 q 4) - lowerS q (r2c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link5_1_0 q*(upperV q (r2c5 q 4) - lowerS q (r2c6 q 4))=n_d4_r2_link5_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link5_1_0,n_d4_r2_link5_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link5_1_0 q := by unfold n_d4_r2_link5_1_0; positivity
  have hd:0<d_d4_r2_link5_1_0 q := by unfold d_d4_r2_link5_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r2_link5_1_1 (q:ℝ):ℝ := 69070941855227674 + 4965174760271064*(q-98) + 152967383527818*(q-98)^2 + 2618138089707*(q-98)^3 + 26886818686*(q-98)^4 + 165668308*(q-98)^5 + 567112*(q-98)^6 + 832*(q-98)^7
private def d_d4_r2_link5_1_1 (q:ℝ):ℝ := 362898693612000 + 22275257331600*(q-98) + 569702657160*(q-98)^2 + 7770910732*(q-98)^3 + 59623512*(q-98)^4 + 243984*(q-98)^5 + 416*(q-98)^6
theorem d4_r2_link5_1_1 {q:ℝ} (hq:98≤q) : 0 < upperS q (r2c5 q 4) - lowerS q (r2c6 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-98 := by linarith
  have he:d_d4_r2_link5_1_1 q*(upperS q (r2c5 q 4) - lowerS q (r2c6 q 4))=n_d4_r2_link5_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d4_r2_link5_1_1,n_d4_r2_link5_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r2_link5_1_1 q := by unfold n_d4_r2_link5_1_1; positivity
  have hd:0<d_d4_r2_link5_1_1 q := by unfold d_d4_r2_link5_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d4_r2_start_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_start_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_finish_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_finish_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link4_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link5_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link5_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link5_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r2_link5_1_1
