import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d6_r0_start_0 (q:ℝ):ℝ := 2735261822 + 3881704448*(q-8) + 2388177630*(q-8)^2 + 841673848*(q-8)^3 + 188065333*(q-8)^4 + 27708126*(q-8)^5 + 2697256*(q-8)^6 + 167536*(q-8)^7 + 6032*(q-8)^8 + 96*(q-8)^9
private def d_d6_r0_start_0 (q:ℝ):ℝ := 87091200000 + 114048000000*(q-8) + 67193280000*(q-8)^2 + 23454864000*(q-8)^3 + 5371832100*(q-8)^4 + 843468116*(q-8)^5 + 91953096*(q-8)^6 + 6872608*(q-8)^7 + 337024*(q-8)^8 + 9792*(q-8)^9 + 128*(q-8)^10
theorem d6_r0_start_0 {q:ℝ} (hq:8≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)))=n_d6_r0_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_start_0,n_d6_r0_start_0]
    ring
  have hn:0<n_d6_r0_start_0 q := by unfold n_d6_r0_start_0; positivity
  have hd:0<d_d6_r0_start_0 q := by unfold d_d6_r0_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_start_1 (q:ℝ):ℝ := 1044899134 + 1447278008*(q-8) + 872933234*(q-8)^2 + 302461858*(q-8)^3 + 66569475*(q-8)^4 + 9673946*(q-8)^5 + 929816*(q-8)^6 + 57072*(q-8)^7 + 2032*(q-8)^8 + 32*(q-8)^9
private def d_d6_r0_start_1 (q:ℝ):ℝ := 10886400000 + 12895200000*(q-8) + 6787260000*(q-8)^2 + 2083450500*(q-8)^3 + 411047700*(q-8)^4 + 54052552*(q-8)^5 + 4737568*(q-8)^6 + 266880*(q-8)^7 + 8768*(q-8)^8 + 128*(q-8)^9
theorem d6_r0_start_1 {q:ℝ} (hq:8≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)))=n_d6_r0_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_start_1,n_d6_r0_start_1]
    ring
  have hn:0<n_d6_r0_start_1 q := by unfold n_d6_r0_start_1; positivity
  have hd:0<d_d6_r0_start_1 q := by unfold d_d6_r0_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_finish_0 (q:ℝ):ℝ := 169597488486 + 209936841024*(q-8) + 115402278690*(q-8)^2 + 36976828974*(q-8)^3 + 7611253329*(q-8)^4 + 1043771326*(q-8)^5 + 95365192*(q-8)^6 + 5597904*(q-8)^7 + 191568*(q-8)^8 + 2912*(q-8)^9
private def d_d6_r0_finish_0 (q:ℝ):ℝ := 141523200000 + 167637600000*(q-8) + 88234380000*(q-8)^2 + 27084856500*(q-8)^3 + 5343620100*(q-8)^4 + 702683176*(q-8)^5 + 61588384*(q-8)^6 + 3469440*(q-8)^7 + 113984*(q-8)^8 + 1664*(q-8)^9
theorem d6_r0_finish_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_finish_0 q*(upperV q (r0c5 q 6))=n_d6_r0_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_finish_0,n_d6_r0_finish_0]
    ring
  have hn:0<n_d6_r0_finish_0 q := by unfold n_d6_r0_finish_0; positivity
  have hd:0<d_d6_r0_finish_0 q := by unfold d_d6_r0_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_finish_1 (q:ℝ):ℝ := 21493374342 + 23413113804*(q-8) + 11150223267*(q-8)^2 + 3032447604*(q-8)^3 + 515139300*(q-8)^4 + 55974048*(q-8)^5 + 3799120*(q-8)^6 + 147264*(q-8)^7 + 2496*(q-8)^8
private def d_d6_r0_finish_1 (q:ℝ):ℝ := 17690400000 + 18743400000*(q-8) + 8686372500*(q-8)^2 + 2299810500*(q-8)^3 + 380476200*(q-8)^4 + 40275872*(q-8)^5 + 2664064*(q-8)^6 + 100672*(q-8)^7 + 1664*(q-8)^8
theorem d6_r0_finish_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_finish_1 q*(upperS q (r0c5 q 6))=n_d6_r0_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_finish_1,n_d6_r0_finish_1]
    ring
  have hn:0<n_d6_r0_finish_1 q := by unfold n_d6_r0_finish_1; positivity
  have hd:0<d_d6_r0_finish_1 q := by unfold d_d6_r0_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_first_0_0 (q:ℝ):ℝ := 174547273 + 205464993*(q-8) + 104803671*(q-8)^2 + 30329429*(q-8)^3 + 5454450*(q-8)^4 + 624792*(q-8)^5 + 44544*(q-8)^6 + 1808*(q-8)^7 + 32*(q-8)^8
private def d_d6_r0_first_0_0 (q:ℝ):ℝ := 3110400000 + 3628800000*(q-8) + 1881360000*(q-8)^2 + 568908000*(q-8)^3 + 110578575*(q-8)^4 + 14326922*(q-8)^5 + 1237336*(q-8)^6 + 68688*(q-8)^7 + 2224*(q-8)^8 + 32*(q-8)^9
theorem d6_r0_first_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r0_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_first_0_0,n_d6_r0_first_0_0]
    ring
  have hn:0<n_d6_r0_first_0_0 q := by unfold n_d6_r0_first_0_0; positivity
  have hd:0<d_d6_r0_first_0_0 q := by unfold d_d6_r0_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_first_0_1 (q:ℝ):ℝ := 17053607842 + 20488659972*(q-8) + 10932238434*(q-8)^2 + 3400364216*(q-8)^3 + 679469025*(q-8)^4 + 90456134*(q-8)^5 + 8022856*(q-8)^6 + 457136*(q-8)^7 + 15184*(q-8)^8 + 224*(q-8)^9
private def d_d6_r0_first_0_1 (q:ℝ):ℝ := 12441600000 + 14515200000*(q-8) + 7525440000*(q-8)^2 + 2275632000*(q-8)^3 + 442314300*(q-8)^4 + 57307688*(q-8)^5 + 4949344*(q-8)^6 + 274752*(q-8)^7 + 8896*(q-8)^8 + 128*(q-8)^9
theorem d6_r0_first_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r0_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_first_0_1,n_d6_r0_first_0_1]
    ring
  have hn:0<n_d6_r0_first_0_1 q := by unfold n_d6_r0_first_0_1; positivity
  have hd:0<d_d6_r0_first_0_1 q := by unfold d_d6_r0_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_first_1_0 (q:ℝ):ℝ := 140807842 + 514059972*(q-8) + 452255934*(q-8)^2 + 194370716*(q-8)^3 + 49263375*(q-8)^4 + 7906730*(q-8)^5 + 817464*(q-8)^6 + 53008*(q-8)^7 + 1968*(q-8)^8 + 32*(q-8)^9
private def d_d6_r0_first_1_0 (q:ℝ):ℝ := 12441600000 + 14515200000*(q-8) + 7525440000*(q-8)^2 + 2275632000*(q-8)^3 + 442314300*(q-8)^4 + 57307688*(q-8)^5 + 4949344*(q-8)^6 + 274752*(q-8)^7 + 8896*(q-8)^8 + 128*(q-8)^9
theorem d6_r0_first_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r0_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_first_1_0,n_d6_r0_first_1_0]
    ring
  have hn:0<n_d6_r0_first_1_0 q := by unfold n_d6_r0_first_1_0; positivity
  have hd:0<d_d6_r0_first_1_0 q := by unfold d_d6_r0_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_first_1_1 (q:ℝ):ℝ := 515507081 + 566213489*(q-8) + 271888304*(q-8)^2 + 74558250*(q-8)^3 + 12771300*(q-8)^4 + 1399328*(q-8)^5 + 95776*(q-8)^6 + 3744*(q-8)^7 + 64*(q-8)^8
private def d_d6_r0_first_1_1 (q:ℝ):ℝ := 388800000 + 405000000*(q-8) + 184545000*(q-8)^2 + 48045375*(q-8)^3 + 7816650*(q-8)^4 + 813784*(q-8)^5 + 52944*(q-8)^6 + 1968*(q-8)^7 + 32*(q-8)^8
theorem d6_r0_first_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r0_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_first_1_1,n_d6_r0_first_1_1]
    ring
  have hn:0<n_d6_r0_first_1_1 q := by unfold n_d6_r0_first_1_1; positivity
  have hd:0<d_d6_r0_first_1_1 q := by unfold d_d6_r0_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_last_0_0 (q:ℝ):ℝ := 174547273 + 205464993*(q-8) + 104803671*(q-8)^2 + 30329429*(q-8)^3 + 5454450*(q-8)^4 + 624792*(q-8)^5 + 44544*(q-8)^6 + 1808*(q-8)^7 + 32*(q-8)^8
private def d_d6_r0_last_0_0 (q:ℝ):ℝ := 3110400000 + 3628800000*(q-8) + 1881360000*(q-8)^2 + 568908000*(q-8)^3 + 110578575*(q-8)^4 + 14326922*(q-8)^5 + 1237336*(q-8)^6 + 68688*(q-8)^7 + 2224*(q-8)^8 + 32*(q-8)^9
theorem d6_r0_last_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r0c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_last_0_0 q*(upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r0c0 q 6))=n_d6_r0_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_last_0_0,n_d6_r0_last_0_0]
    ring
  have hn:0<n_d6_r0_last_0_0 q := by unfold n_d6_r0_last_0_0; positivity
  have hd:0<d_d6_r0_last_0_0 q := by unfold d_d6_r0_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_last_0_1 (q:ℝ):ℝ := 17053607842 + 20828859972*(q-8) + 11292688434*(q-8)^2 + 3567409841*(q-8)^3 + 723696150*(q-8)^4 + 97772984*(q-8)^5 + 8797392*(q-8)^6 + 508368*(q-8)^7 + 17120*(q-8)^8 + 256*(q-8)^9
private def d_d6_r0_last_0_1 (q:ℝ):ℝ := 12441600000 + 14515200000*(q-8) + 7525440000*(q-8)^2 + 2275632000*(q-8)^3 + 442314300*(q-8)^4 + 57307688*(q-8)^5 + 4949344*(q-8)^6 + 274752*(q-8)^7 + 8896*(q-8)^8 + 128*(q-8)^9
theorem d6_r0_last_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r0c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_last_0_1 q*(upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r0c0 q 6))=n_d6_r0_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_last_0_1,n_d6_r0_last_0_1]
    ring
  have hn:0<n_d6_r0_last_0_1 q := by unfold n_d6_r0_last_0_1; positivity
  have hd:0<d_d6_r0_last_0_1 q := by unfold d_d6_r0_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_last_1_0 (q:ℝ):ℝ := 140807842 + 173859972*(q-8) + 91805934*(q-8)^2 + 27325091*(q-8)^3 + 5036250*(q-8)^4 + 589880*(q-8)^5 + 42928*(q-8)^6 + 1776*(q-8)^7 + 32*(q-8)^8
private def d_d6_r0_last_1_0 (q:ℝ):ℝ := 12441600000 + 14515200000*(q-8) + 7525440000*(q-8)^2 + 2275632000*(q-8)^3 + 442314300*(q-8)^4 + 57307688*(q-8)^5 + 4949344*(q-8)^6 + 274752*(q-8)^7 + 8896*(q-8)^8 + 128*(q-8)^9
theorem d6_r0_last_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r0c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_last_1_0 q*(upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r0c0 q 6))=n_d6_r0_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_last_1_0,n_d6_r0_last_1_0]
    ring
  have hn:0<n_d6_r0_last_1_0 q := by unfold n_d6_r0_last_1_0; positivity
  have hd:0<d_d6_r0_last_1_0 q := by unfold d_d6_r0_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_last_1_1 (q:ℝ):ℝ := 515507081 + 566213489*(q-8) + 271888304*(q-8)^2 + 74558250*(q-8)^3 + 12771300*(q-8)^4 + 1399328*(q-8)^5 + 95776*(q-8)^6 + 3744*(q-8)^7 + 64*(q-8)^8
private def d_d6_r0_last_1_1 (q:ℝ):ℝ := 388800000 + 405000000*(q-8) + 184545000*(q-8)^2 + 48045375*(q-8)^3 + 7816650*(q-8)^4 + 813784*(q-8)^5 + 52944*(q-8)^6 + 1968*(q-8)^7 + 32*(q-8)^8
theorem d6_r0_last_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r0c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_last_1_1 q*(upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r0c0 q 6))=n_d6_r0_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_last_1_1,n_d6_r0_last_1_1]
    ring
  have hn:0<n_d6_r0_last_1_1 q := by unfold n_d6_r0_last_1_1; positivity
  have hd:0<d_d6_r0_last_1_1 q := by unfold d_d6_r0_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link0_0_0 (q:ℝ):ℝ := 1477293986 + 1603068868*(q-8) + 757546194*(q-8)^2 + 204023287*(q-8)^3 + 34296866*(q-8)^4 + 3688024*(q-8)^5 + 247856*(q-8)^6 + 9520*(q-8)^7 + 160*(q-8)^8
private def d_d6_r0_link0_0_0 (q:ℝ):ℝ := 99532800000 + 128563200000*(q-8) + 74718720000*(q-8)^2 + 25730496000*(q-8)^3 + 5814146400*(q-8)^4 + 900775804*(q-8)^5 + 96902440*(q-8)^6 + 7147360*(q-8)^7 + 345920*(q-8)^8 + 9920*(q-8)^9 + 128*(q-8)^10
theorem d6_r0_link0_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c0 q 6) - lowerV q (r0c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link0_0_0 q*(upperV q (r0c0 q 6) - lowerV q (r0c1 q 6))=n_d6_r0_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link0_0_0,n_d6_r0_link0_0_0]
    ring
  have hn:0<n_d6_r0_link0_0_0 q := by unfold n_d6_r0_link0_0_0; positivity
  have hd:0<d_d6_r0_link0_0_0 q := by unfold d_d6_r0_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link0_0_1 (q:ℝ):ℝ := 143207043986 + 190909687618*(q-8) + 114539596194*(q-8)^2 + 40729684537*(q-8)^3 + 9506463491*(q-8)^4 + 1521809454*(q-8)^5 + 169212968*(q-8)^6 + 12904704*(q-8)^7 + 646000*(q-8)^8 + 19168*(q-8)^9 + 256*(q-8)^10
private def d_d6_r0_link0_0_1 (q:ℝ):ℝ := 99532800000 + 128563200000*(q-8) + 74718720000*(q-8)^2 + 25730496000*(q-8)^3 + 5814146400*(q-8)^4 + 900775804*(q-8)^5 + 96902440*(q-8)^6 + 7147360*(q-8)^7 + 345920*(q-8)^8 + 9920*(q-8)^9 + 128*(q-8)^10
theorem d6_r0_link0_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c0 q 6) - lowerV q (r0c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link0_0_1 q*(upperS q (r0c0 q 6) - lowerV q (r0c1 q 6))=n_d6_r0_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link0_0_1,n_d6_r0_link0_0_1]
    ring
  have hn:0<n_d6_r0_link0_0_1 q := by unfold n_d6_r0_link0_0_1; positivity
  have hd:0<d_d6_r0_link0_0_1 q := by unfold d_d6_r0_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link0_1_0 (q:ℝ):ℝ := 142544546 + 131986236*(q-8) + 52146717*(q-8)^2 + 11415358*(q-8)^3 + 1497000*(q-8)^4 + 117680*(q-8)^5 + 5136*(q-8)^6 + 96*(q-8)^7
private def d_d6_r0_link0_1_0 (q:ℝ):ℝ := 6220800000 + 7257600000*(q-8) + 3762720000*(q-8)^2 + 1137816000*(q-8)^3 + 221157150*(q-8)^4 + 28653844*(q-8)^5 + 2474672*(q-8)^6 + 137376*(q-8)^7 + 4448*(q-8)^8 + 64*(q-8)^9
theorem d6_r0_link0_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c0 q 6) - lowerS q (r0c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link0_1_0 q*(upperV q (r0c0 q 6) - lowerS q (r0c1 q 6))=n_d6_r0_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link0_1_0,n_d6_r0_link0_1_0]
    ring
  have hn:0<n_d6_r0_link0_1_0 q := by unfold n_d6_r0_link0_1_0; positivity
  have hd:0<d_d6_r0_link0_1_0 q := by unfold d_d6_r0_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link0_1_1 (q:ℝ):ℝ := 18001307842 + 21712772472*(q-8) + 11645949684*(q-8)^2 + 3645831341*(q-8)^3 + 734139750*(q-8)^4 + 98607320*(q-8)^5 + 8834416*(q-8)^6 + 509072*(q-8)^7 + 17120*(q-8)^8 + 256*(q-8)^9
private def d_d6_r0_link0_1_1 (q:ℝ):ℝ := 12441600000 + 14515200000*(q-8) + 7525440000*(q-8)^2 + 2275632000*(q-8)^3 + 442314300*(q-8)^4 + 57307688*(q-8)^5 + 4949344*(q-8)^6 + 274752*(q-8)^7 + 8896*(q-8)^8 + 128*(q-8)^9
theorem d6_r0_link0_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c0 q 6) - lowerS q (r0c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link0_1_1 q*(upperS q (r0c0 q 6) - lowerS q (r0c1 q 6))=n_d6_r0_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link0_1_1,n_d6_r0_link0_1_1]
    ring
  have hn:0<n_d6_r0_link0_1_1 q := by unfold n_d6_r0_link0_1_1; positivity
  have hd:0<d_d6_r0_link0_1_1 q := by unfold d_d6_r0_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link1_0_0 (q:ℝ):ℝ := 168468809 + 202317217*(q-8) + 104193111*(q-8)^2 + 30276853*(q-8)^3 + 5452754*(q-8)^4 + 624792*(q-8)^5 + 44544*(q-8)^6 + 1808*(q-8)^7 + 32*(q-8)^8
private def d_d6_r0_link1_0_0 (q:ℝ):ℝ := 24883200000 + 32140800000*(q-8) + 18679680000*(q-8)^2 + 6432624000*(q-8)^3 + 1453536600*(q-8)^4 + 225193951*(q-8)^5 + 24225610*(q-8)^6 + 1786840*(q-8)^7 + 86480*(q-8)^8 + 2480*(q-8)^9 + 32*(q-8)^10
theorem d6_r0_link1_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c1 q 6) - lowerV q (r0c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link1_0_0 q*(upperV q (r0c1 q 6) - lowerV q (r0c2 q 6))=n_d6_r0_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link1_0_0,n_d6_r0_link1_0_0]
    ring
  have hn:0<n_d6_r0_link1_0_0 q := by unfold n_d6_r0_link1_0_0; positivity
  have hd:0<d_d6_r0_link1_0_0 q := by unfold d_d6_r0_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link1_0_1 (q:ℝ):ℝ := 17029293986 + 20816268868*(q-8) + 11290246194*(q-8)^2 + 3567199537*(q-8)^3 + 723689366*(q-8)^4 + 97772984*(q-8)^5 + 8797392*(q-8)^6 + 508368*(q-8)^7 + 17120*(q-8)^8 + 256*(q-8)^9
private def d_d6_r0_link1_0_1 (q:ℝ):ℝ := 99532800000 + 128563200000*(q-8) + 74718720000*(q-8)^2 + 25730496000*(q-8)^3 + 5814146400*(q-8)^4 + 900775804*(q-8)^5 + 96902440*(q-8)^6 + 7147360*(q-8)^7 + 345920*(q-8)^8 + 9920*(q-8)^9 + 128*(q-8)^10
theorem d6_r0_link1_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c1 q 6) - lowerV q (r0c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link1_0_1 q*(upperS q (r0c1 q 6) - lowerV q (r0c2 q 6))=n_d6_r0_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link1_0_1,n_d6_r0_link1_0_1]
    ring
  have hn:0<n_d6_r0_link1_0_1 q := by unfold n_d6_r0_link1_0_1; positivity
  have hd:0<d_d6_r0_link1_0_1 q := by unfold d_d6_r0_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link1_1_0 (q:ℝ):ℝ := 116493986 + 161268868*(q-8) + 89363694*(q-8)^2 + 27114787*(q-8)^3 + 5029466*(q-8)^4 + 589880*(q-8)^5 + 42928*(q-8)^6 + 1776*(q-8)^7 + 32*(q-8)^8
private def d_d6_r0_link1_1_0 (q:ℝ):ℝ := 99532800000 + 128563200000*(q-8) + 74718720000*(q-8)^2 + 25730496000*(q-8)^3 + 5814146400*(q-8)^4 + 900775804*(q-8)^5 + 96902440*(q-8)^6 + 7147360*(q-8)^7 + 345920*(q-8)^8 + 9920*(q-8)^9 + 128*(q-8)^10
theorem d6_r0_link1_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c1 q 6) - lowerS q (r0c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link1_1_0 q*(upperV q (r0c1 q 6) - lowerS q (r0c2 q 6))=n_d6_r0_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link1_1_0,n_d6_r0_link1_1_0]
    ring
  have hn:0<n_d6_r0_link1_1_0 q := by unfold n_d6_r0_link1_1_0; positivity
  have hd:0<d_d6_r0_link1_1_0 q := by unfold d_d6_r0_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link1_1_1 (q:ℝ):ℝ := 514747273 + 565914993*(q-8) + 271849296*(q-8)^2 + 74556554*(q-8)^3 + 12771300*(q-8)^4 + 1399328*(q-8)^5 + 95776*(q-8)^6 + 3744*(q-8)^7 + 64*(q-8)^8
private def d_d6_r0_link1_1_1 (q:ℝ):ℝ := 3110400000 + 3628800000*(q-8) + 1881360000*(q-8)^2 + 568908000*(q-8)^3 + 110578575*(q-8)^4 + 14326922*(q-8)^5 + 1237336*(q-8)^6 + 68688*(q-8)^7 + 2224*(q-8)^8 + 32*(q-8)^9
theorem d6_r0_link1_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c1 q 6) - lowerS q (r0c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link1_1_1 q*(upperS q (r0c1 q 6) - lowerS q (r0c2 q 6))=n_d6_r0_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link1_1_1,n_d6_r0_link1_1_1]
    ring
  have hn:0<n_d6_r0_link1_1_1 q := by unfold n_d6_r0_link1_1_1; positivity
  have hd:0<d_d6_r0_link1_1_1 q := by unfold d_d6_r0_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link2_0_0 (q:ℝ):ℝ := 3360436789 + 3724493453*(q-8) + 1792100529*(q-8)^2 + 490522997*(q-8)^3 + 83722666*(q-8)^4 + 9138520*(q-8)^5 + 623584*(q-8)^6 + 24336*(q-8)^7 + 416*(q-8)^8
private def d_d6_r0_link2_0_0 (q:ℝ):ℝ := 323481600000 + 417830400000*(q-8) + 242835840000*(q-8)^2 + 83624112000*(q-8)^3 + 18895975800*(q-8)^4 + 2927521363*(q-8)^5 + 314932930*(q-8)^6 + 23228920*(q-8)^7 + 1124240*(q-8)^8 + 32240*(q-8)^9 + 416*(q-8)^10
theorem d6_r0_link2_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c2 q 6) - lowerV q (r0c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link2_0_0 q*(upperV q (r0c2 q 6) - lowerV q (r0c3 q 6))=n_d6_r0_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link2_0_0,n_d6_r0_link2_0_0]
    ring
  have hn:0<n_d6_r0_link2_0_0 q := by unfold n_d6_r0_link2_0_0; positivity
  have hd:0<d_d6_r0_link2_0_0 q := by unfold d_d6_r0_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link2_0_1 (q:ℝ):ℝ := 243752590906 + 293732373812*(q-8) + 157209933366*(q-8)^2 + 49061100113*(q-8)^3 + 9839785414*(q-8)^4 + 1315389560*(q-8)^5 + 117208208*(q-8)^6 + 6712784*(q-8)^7 + 224224*(q-8)^8 + 3328*(q-8)^9
private def d_d6_r0_link2_0_1 (q:ℝ):ℝ := 1293926400000 + 1671321600000*(q-8) + 971343360000*(q-8)^2 + 334496448000*(q-8)^3 + 75583903200*(q-8)^4 + 11710085452*(q-8)^5 + 1259731720*(q-8)^6 + 92915680*(q-8)^7 + 4496960*(q-8)^8 + 128960*(q-8)^9 + 1664*(q-8)^10
theorem d6_r0_link2_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c2 q 6) - lowerV q (r0c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link2_0_1 q*(upperS q (r0c2 q 6) - lowerV q (r0c3 q 6))=n_d6_r0_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link2_0_1,n_d6_r0_link2_0_1]
    ring
  have hn:0<n_d6_r0_link2_0_1 q := by unfold n_d6_r0_link2_0_1; positivity
  have hd:0<d_d6_r0_link2_0_1 q := by unfold d_d6_r0_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link2_1_0 (q:ℝ):ℝ := 236170990906 + 285518973812*(q-8) + 153321730866*(q-8)^2 + 48010469363*(q-8)^3 + 9662542114*(q-8)^4 + 1296272072*(q-8)^5 + 115920688*(q-8)^6 + 6663280*(q-8)^7 + 223392*(q-8)^8 + 3328*(q-8)^9
private def d_d6_r0_link2_1_0 (q:ℝ):ℝ := 1293926400000 + 1671321600000*(q-8) + 971343360000*(q-8)^2 + 334496448000*(q-8)^3 + 75583903200*(q-8)^4 + 11710085452*(q-8)^5 + 1259731720*(q-8)^6 + 92915680*(q-8)^7 + 4496960*(q-8)^8 + 128960*(q-8)^9 + 1664*(q-8)^10
theorem d6_r0_link2_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c2 q 6) - lowerS q (r0c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link2_1_0 q*(upperV q (r0c2 q 6) - lowerS q (r0c3 q 6))=n_d6_r0_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link2_1_0,n_d6_r0_link2_1_0]
    ring
  have hn:0<n_d6_r0_link2_1_0 q := by unfold n_d6_r0_link2_1_0; positivity
  have hd:0<d_d6_r0_link2_1_0 q := by unfold d_d6_r0_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link2_1_1 (q:ℝ):ℝ := 14577557333 + 15813848265*(q-8) + 7503370908*(q-8)^2 + 2034249808*(q-8)^3 + 344701176*(q-8)^4 + 37384464*(q-8)^5 + 2534272*(q-8)^6 + 98176*(q-8)^7 + 1664*(q-8)^8
private def d_d6_r0_link2_1_1 (q:ℝ):ℝ := 40435200000 + 47174400000*(q-8) + 24457680000*(q-8)^2 + 7395804000*(q-8)^3 + 1437521475*(q-8)^4 + 186249986*(q-8)^5 + 16085368*(q-8)^6 + 892944*(q-8)^7 + 28912*(q-8)^8 + 416*(q-8)^9
theorem d6_r0_link2_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c2 q 6) - lowerS q (r0c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link2_1_1 q*(upperS q (r0c2 q 6) - lowerS q (r0c3 q 6))=n_d6_r0_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link2_1_1,n_d6_r0_link2_1_1]
    ring
  have hn:0<n_d6_r0_link2_1_1 q := by unfold n_d6_r0_link2_1_1; positivity
  have hd:0<d_d6_r0_link2_1_1 q := by unfold d_d6_r0_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link3_0_0 (q:ℝ):ℝ := 8349959994 + 9798452340*(q-8) + 4910781210*(q-8)^2 + 1384318245*(q-8)^3 + 241362870*(q-8)^4 + 26752136*(q-8)^5 + 1845584*(q-8)^6 + 72592*(q-8)^7 + 1248*(q-8)^8
private def d_d6_r0_link3_0_0 (q:ℝ):ℝ := 1293926400000 + 1671321600000*(q-8) + 971343360000*(q-8)^2 + 334496448000*(q-8)^3 + 75583903200*(q-8)^4 + 11710085452*(q-8)^5 + 1259731720*(q-8)^6 + 92915680*(q-8)^7 + 4496960*(q-8)^8 + 128960*(q-8)^9 + 1664*(q-8)^10
theorem d6_r0_link3_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c3 q 6) - lowerV q (r0c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link3_0_0 q*(upperV q (r0c3 q 6) - lowerV q (r0c4 q 6))=n_d6_r0_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link3_0_0,n_d6_r0_link3_0_0]
    ring
  have hn:0<n_d6_r0_link3_0_0 q := by unfold n_d6_r0_link3_0_0; positivity
  have hd:0<d_d6_r0_link3_0_0 q := by unfold d_d6_r0_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link3_0_1 (q:ℝ):ℝ := 542850234 + 531384492*(q-8) + 217493811*(q-8)^2 + 48628578*(q-8)^3 + 6449304*(q-8)^4 + 509392*(q-8)^5 + 22256*(q-8)^6 + 416*(q-8)^7
private def d_d6_r0_link3_0_1 (q:ℝ):ℝ := 80870400000 + 94348800000*(q-8) + 48915360000*(q-8)^2 + 14791608000*(q-8)^3 + 2875042950*(q-8)^4 + 372499972*(q-8)^5 + 32170736*(q-8)^6 + 1785888*(q-8)^7 + 57824*(q-8)^8 + 832*(q-8)^9
theorem d6_r0_link3_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c3 q 6) - lowerV q (r0c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link3_0_1 q*(upperS q (r0c3 q 6) - lowerV q (r0c4 q 6))=n_d6_r0_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link3_0_1,n_d6_r0_link3_0_1]
    ring
  have hn:0<n_d6_r0_link3_0_1 q := by unfold n_d6_r0_link3_0_1; positivity
  have hd:0<d_d6_r0_link3_0_1 q := by unfold d_d6_r0_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link3_1_0 (q:ℝ):ℝ := 1790183909994 + 2397495696090*(q-8) + 1444758411210*(q-8)^2 + 515924665995*(q-8)^3 + 120910951845*(q-8)^4 + 19432147522*(q-8)^5 + 2168974392*(q-8)^6 + 166026432*(q-8)^7 + 8341008*(q-8)^8 + 248352*(q-8)^9 + 3328*(q-8)^10
private def d_d6_r0_link3_1_0 (q:ℝ):ℝ := 1293926400000 + 1671321600000*(q-8) + 971343360000*(q-8)^2 + 334496448000*(q-8)^3 + 75583903200*(q-8)^4 + 11710085452*(q-8)^5 + 1259731720*(q-8)^6 + 92915680*(q-8)^7 + 4496960*(q-8)^8 + 128960*(q-8)^9 + 1664*(q-8)^10
theorem d6_r0_link3_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c3 q 6) - lowerS q (r0c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link3_1_0 q*(upperV q (r0c3 q 6) - lowerS q (r0c4 q 6))=n_d6_r0_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link3_1_0,n_d6_r0_link3_1_0]
    ring
  have hn:0<n_d6_r0_link3_1_0 q := by unfold n_d6_r0_link3_1_0; positivity
  have hd:0<d_d6_r0_link3_1_0 q := by unfold d_d6_r0_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link3_1_1 (q:ℝ):ℝ := 223814944218 + 271683768984*(q-8) + 146588316372*(q-8)^2 + 46145634531*(q-8)^3 + 9340550058*(q-8)^4 + 1260736776*(q-8)^5 + 113470864*(q-8)^6 + 6566768*(q-8)^7 + 221728*(q-8)^8 + 3328*(q-8)^9
private def d_d6_r0_link3_1_1 (q:ℝ):ℝ := 161740800000 + 188697600000*(q-8) + 97830720000*(q-8)^2 + 29583216000*(q-8)^3 + 5750085900*(q-8)^4 + 744999944*(q-8)^5 + 64341472*(q-8)^6 + 3571776*(q-8)^7 + 115648*(q-8)^8 + 1664*(q-8)^9
theorem d6_r0_link3_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c3 q 6) - lowerS q (r0c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link3_1_1 q*(upperS q (r0c3 q 6) - lowerS q (r0c4 q 6))=n_d6_r0_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link3_1_1,n_d6_r0_link3_1_1]
    ring
  have hn:0<n_d6_r0_link3_1_1 q := by unfold n_d6_r0_link3_1_1; positivity
  have hd:0<d_d6_r0_link3_1_1 q := by unfold d_d6_r0_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link4_0_0 (q:ℝ):ℝ := 9318844218 + 10421306484*(q-8) + 5070820122*(q-8)^2 + 1404863781*(q-8)^3 + 242680758*(q-8)^4 + 26785928*(q-8)^5 + 1845584*(q-8)^6 + 72592*(q-8)^7 + 1248*(q-8)^8
private def d_d6_r0_link4_0_0 (q:ℝ):ℝ := 161740800000 + 188697600000*(q-8) + 97830720000*(q-8)^2 + 29583216000*(q-8)^3 + 5750085900*(q-8)^4 + 744999944*(q-8)^5 + 64341472*(q-8)^6 + 3571776*(q-8)^7 + 115648*(q-8)^8 + 1664*(q-8)^9
theorem d6_r0_link4_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c4 q 6) - lowerV q (r0c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link4_0_0 q*(upperV q (r0c4 q 6) - lowerV q (r0c5 q 6))=n_d6_r0_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link4_0_0,n_d6_r0_link4_0_0]
    ring
  have hn:0<n_d6_r0_link4_0_0 q := by unfold n_d6_r0_link4_0_0; positivity
  have hd:0<d_d6_r0_link4_0_0 q := by unfold d_d6_r0_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link4_0_1 (q:ℝ):ℝ := 603405498 + 562743468*(q-8) + 223576371*(q-8)^2 + 49152354*(q-8)^3 + 6466200*(q-8)^4 + 509392*(q-8)^5 + 22256*(q-8)^6 + 416*(q-8)^7
private def d_d6_r0_link4_0_1 (q:ℝ):ℝ := 10108800000 + 10530000000*(q-8) + 4798170000*(q-8)^2 + 1249179750*(q-8)^3 + 203232900*(q-8)^4 + 21158384*(q-8)^5 + 1376544*(q-8)^6 + 51168*(q-8)^7 + 832*(q-8)^8
theorem d6_r0_link4_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c4 q 6) - lowerV q (r0c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link4_0_1 q*(upperS q (r0c4 q 6) - lowerV q (r0c5 q 6))=n_d6_r0_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link4_0_1,n_d6_r0_link4_0_1]
    ring
  have hn:0<n_d6_r0_link4_0_1 q := by unfold n_d6_r0_link4_0_1; positivity
  have hd:0<d_d6_r0_link4_0_1 q := by unfold d_d6_r0_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link4_1_0 (q:ℝ):ℝ := 1791152794218 + 2398118550234*(q-8) + 1444918450122*(q-8)^2 + 515945211531*(q-8)^3 + 120912269733*(q-8)^4 + 19432181314*(q-8)^5 + 2168974392*(q-8)^6 + 166026432*(q-8)^7 + 8341008*(q-8)^8 + 248352*(q-8)^9 + 3328*(q-8)^10
private def d_d6_r0_link4_1_0 (q:ℝ):ℝ := 161740800000 + 188697600000*(q-8) + 97830720000*(q-8)^2 + 29583216000*(q-8)^3 + 5750085900*(q-8)^4 + 744999944*(q-8)^5 + 64341472*(q-8)^6 + 3571776*(q-8)^7 + 115648*(q-8)^8 + 1664*(q-8)^9
theorem d6_r0_link4_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (r0c4 q 6) - lowerS q (r0c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link4_1_0 q*(upperV q (r0c4 q 6) - lowerS q (r0c5 q 6))=n_d6_r0_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link4_1_0,n_d6_r0_link4_1_0]
    ring
  have hn:0<n_d6_r0_link4_1_0 q := by unfold n_d6_r0_link4_1_0; positivity
  have hd:0<d_d6_r0_link4_1_0 q := by unfold d_d6_r0_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r0_link4_1_1 (q:ℝ):ℝ := 223936054746 + 271746486936*(q-8) + 146600481492*(q-8)^2 + 46146682083*(q-8)^3 + 9340583850*(q-8)^4 + 1260736776*(q-8)^5 + 113470864*(q-8)^6 + 6566768*(q-8)^7 + 221728*(q-8)^8 + 3328*(q-8)^9
private def d_d6_r0_link4_1_1 (q:ℝ):ℝ := 20217600000 + 21060000000*(q-8) + 9596340000*(q-8)^2 + 2498359500*(q-8)^3 + 406465800*(q-8)^4 + 42316768*(q-8)^5 + 2753088*(q-8)^6 + 102336*(q-8)^7 + 1664*(q-8)^8
theorem d6_r0_link4_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (r0c4 q 6) - lowerS q (r0c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-8 := by linarith
  have he:d_d6_r0_link4_1_1 q*(upperS q (r0c4 q 6) - lowerS q (r0c5 q 6))=n_d6_r0_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r0_link4_1_1,n_d6_r0_link4_1_1]
    ring
  have hn:0<n_d6_r0_link4_1_1 q := by unfold n_d6_r0_link4_1_1; positivity
  have hd:0<d_d6_r0_link4_1_1 q := by unfold d_d6_r0_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d6_r0_start_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_start_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_finish_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_finish_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r0_link4_1_1
