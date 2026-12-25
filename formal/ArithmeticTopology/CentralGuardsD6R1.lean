import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d6_r1_start_0 (q:ℝ):ℝ := 10065462127 + 12091288622*(q-9) + 6362821880*(q-9)^2 + 1931171176*(q-9)^3 + 373362899*(q-9)^4 + 47759806*(q-9)^5 + 4046968*(q-9)^6 + 219248*(q-9)^7 + 6896*(q-9)^8 + 96*(q-9)^9
private def d_d6_r1_start_0 (q:ℝ):ℝ := 298101816864 + 345106433412*(q-9) + 179756961912*(q-9)^2 + 55476187992*(q-9)^3 + 11233862752*(q-9)^4 + 1559650852*(q-9)^5 + 150347432*(q-9)^6 + 9936672*(q-9)^7 + 430912*(q-9)^8 + 11072*(q-9)^9 + 128*(q-9)^10
theorem d6_r1_start_0 {q:ℝ} (hq:9≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)))=n_d6_r1_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_start_0,n_d6_r1_start_0]
    ring
  have hn:0<n_d6_r1_start_0 q := by unfold n_d6_r1_start_0; positivity
  have hd:0<d_d6_r1_start_0 q := by unfold d_d6_r1_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_start_1 (q:ℝ):ℝ := 3744804607 + 4421172624*(q-9) + 2291678918*(q-9)^2 + 686189538*(q-9)^3 + 131030237*(q-9)^4 + 16569178*(q-9)^5 + 1388904*(q-9)^6 + 74480*(q-9)^7 + 2320*(q-9)^8 + 32*(q-9)^9
private def d_d6_r1_start_1 (q:ℝ):ℝ := 33122424096 + 34664889924*(q-9) + 16121341332*(q-9)^2 + 4372760740*(q-9)^3 + 762344668*(q-9)^4 + 88589576*(q-9)^5 + 6861984*(q-9)^6 + 341632*(q-9)^7 + 9920*(q-9)^8 + 128*(q-9)^9
theorem d6_r1_start_1 {q:ℝ} (hq:9≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)))=n_d6_r1_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_start_1,n_d6_r1_start_1]
    ring
  have hn:0<n_d6_r1_start_1 q := by unfold n_d6_r1_start_1; positivity
  have hd:0<d_d6_r1_start_1 q := by unfold d_d6_r1_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_finish_0 (q:ℝ):ℝ := 540669619405 + 587948690504*(q-9) + 283991501446*(q-9)^2 + 79973758446*(q-9)^3 + 14470291151*(q-9)^4 + 1744613182*(q-9)^5 + 140159032*(q-9)^6 + 7235280*(q-9)^7 + 217776*(q-9)^8 + 2912*(q-9)^9
private def d_d6_r1_finish_0 (q:ℝ):ℝ := 430591513248 + 450643569012*(q-9) + 209577437316*(q-9)^2 + 56845889620*(q-9)^3 + 9910480684*(q-9)^4 + 1151664488*(q-9)^5 + 89205792*(q-9)^6 + 4441216*(q-9)^7 + 128960*(q-9)^8 + 1664*(q-9)^9
theorem d6_r1_finish_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_finish_0 q*(upperV q (r1c5 q 6))=n_d6_r1_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_finish_0,n_d6_r1_finish_0]
    ring
  have hn:0<n_d6_r1_finish_0 q := by unfold n_d6_r1_finish_0; positivity
  have hd:0<d_d6_r1_finish_0 q := by unfold d_d6_r1_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_finish_1 (q:ℝ):ℝ := 59664221245 + 57175176126*(q-9) + 23958291591*(q-9)^2 + 5734021700*(q-9)^3 + 857325300*(q-9)^4 + 82001088*(q-9)^5 + 4899856*(q-9)^6 + 167232*(q-9)^7 + 2496*(q-9)^8
private def d_d6_r1_finish_1 (q:ℝ):ℝ := 47843501472 + 44755563060*(q-9) + 18313541584*(q-9)^2 + 4281372004*(q-9)^3 + 625456520*(q-9)^4 + 58467552*(q-9)^5 + 3415360*(q-9)^6 + 113984*(q-9)^7 + 1664*(q-9)^8
theorem d6_r1_finish_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_finish_1 q*(upperS q (r1c5 q 6))=n_d6_r1_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_finish_1,n_d6_r1_finish_1]
    ring
  have hn:0<n_d6_r1_finish_1 q := by unfold n_d6_r1_finish_1; positivity
  have hd:0<d_d6_r1_finish_1 q := by unfold d_d6_r1_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_first_0_0 (q:ℝ):ℝ := 521270992 + 531282558*(q-9) + 235473602*(q-9)^2 + 59351101*(q-9)^3 + 9312090*(q-9)^4 + 931816*(q-9)^5 + 58096*(q-9)^6 + 2064*(q-9)^7 + 32*(q-9)^8
private def d_d6_r1_first_0_0 (q:ℝ):ℝ := 9315681777 + 9620115822*(q-9) + 4414890582*(q-9)^2 + 1181769552*(q-9)^3 + 203337017*(q-9)^4 + 23321962*(q-9)^5 + 1783112*(q-9)^6 + 87632*(q-9)^7 + 2512*(q-9)^8 + 32*(q-9)^9
theorem d6_r1_first_0_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r1_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_first_0_0,n_d6_r1_first_0_0]
    ring
  have hn:0<n_d6_r1_first_0_0 q := by unfold n_d6_r1_first_0_0; positivity
  have hd:0<d_d6_r1_first_0_0 q := by unfold d_d6_r1_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_first_0_1 (q:ℝ):ℝ := 52653291023 + 55775846834*(q-9) + 26245082484*(q-9)^2 + 7200127656*(q-9)^3 + 1269183399*(q-9)^4 + 149071654*(q-9)^5 + 11666776*(q-9)^6 + 586672*(q-9)^7 + 17200*(q-9)^8 + 224*(q-9)^9
private def d_d6_r1_first_0_1 (q:ℝ):ℝ := 37262727108 + 38480463288*(q-9) + 17659562328*(q-9)^2 + 4727078208*(q-9)^3 + 813348068*(q-9)^4 + 93287848*(q-9)^5 + 7132448*(q-9)^6 + 350528*(q-9)^7 + 10048*(q-9)^8 + 128*(q-9)^9
theorem d6_r1_first_0_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r1_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_first_0_1,n_d6_r1_first_0_1]
    ring
  have hn:0<n_d6_r1_first_0_1 q := by unfold n_d6_r1_first_0_1; positivity
  have hd:0<d_d6_r1_first_0_1 q := by unfold d_d6_r1_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_first_1_0 (q:ℝ):ℝ := 1359537041 + 2243563010*(q-9) + 1423447016*(q-9)^2 + 488808972*(q-9)^3 + 103056057*(q-9)^4 + 14038922*(q-9)^5 + 1246312*(q-9)^6 + 69904*(q-9)^7 + 2256*(q-9)^8 + 32*(q-9)^9
private def d_d6_r1_first_1_0 (q:ℝ):ℝ := 37262727108 + 38480463288*(q-9) + 17659562328*(q-9)^2 + 4727078208*(q-9)^3 + 813348068*(q-9)^4 + 93287848*(q-9)^5 + 7132448*(q-9)^6 + 350528*(q-9)^7 + 10048*(q-9)^8 + 128*(q-9)^9
theorem d6_r1_first_1_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r1_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_first_1_0,n_d6_r1_first_1_0]
    ring
  have hn:0<n_d6_r1_first_1_0 q := by unfold n_d6_r1_first_1_0; positivity
  have hd:0<d_d6_r1_first_1_0 q := by unfold d_d6_r1_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_first_1_1 (q:ℝ):ℝ := 1442437336 + 1392348063*(q-9) + 587701190*(q-9)^2 + 141686874*(q-9)^3 + 21340100*(q-9)^4 + 2056192*(q-9)^5 + 123776*(q-9)^6 + 4256*(q-9)^7 + 64*(q-9)^8
private def d_d6_r1_first_1_1 (q:ℝ):ℝ := 1035075753 + 953893341*(q-9) + 384555249*(q-9)^2 + 88579367*(q-9)^3 + 12750850*(q-9)^4 + 1174568*(q-9)^5 + 67616*(q-9)^6 + 2224*(q-9)^7 + 32*(q-9)^8
theorem d6_r1_first_1_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r1_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_first_1_1,n_d6_r1_first_1_1]
    ring
  have hn:0<n_d6_r1_first_1_1 q := by unfold n_d6_r1_first_1_1; positivity
  have hd:0<d_d6_r1_first_1_1 q := by unfold d_d6_r1_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_last_0_0 (q:ℝ):ℝ := 521270992 + 531282558*(q-9) + 235473602*(q-9)^2 + 59351101*(q-9)^3 + 9312090*(q-9)^4 + 931816*(q-9)^5 + 58096*(q-9)^6 + 2064*(q-9)^7 + 32*(q-9)^8
private def d_d6_r1_last_0_0 (q:ℝ):ℝ := 9315681777 + 9620115822*(q-9) + 4414890582*(q-9)^2 + 1181769552*(q-9)^3 + 203337017*(q-9)^4 + 23321962*(q-9)^5 + 1783112*(q-9)^6 + 87632*(q-9)^7 + 2512*(q-9)^8 + 32*(q-9)^9
theorem d6_r1_last_0_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r1c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_last_0_0 q*(upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r1c0 q 6))=n_d6_r1_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_last_0_0,n_d6_r1_last_0_0]
    ring
  have hn:0<n_d6_r1_last_0_0 q := by unfold n_d6_r1_last_0_0; positivity
  have hd:0<d_d6_r1_last_0_0 q := by unfold d_d6_r1_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_last_0_1 (q:ℝ):ℝ := 52653291023 + 56695914170*(q-9) + 27105766389*(q-9)^2 + 7552311148*(q-9)^3 + 1351517476*(q-9)^4 + 161099664*(q-9)^5 + 12791152*(q-9)^6 + 652352*(q-9)^7 + 19392*(q-9)^8 + 256*(q-9)^9
private def d_d6_r1_last_0_1 (q:ℝ):ℝ := 37262727108 + 38480463288*(q-9) + 17659562328*(q-9)^2 + 4727078208*(q-9)^3 + 813348068*(q-9)^4 + 93287848*(q-9)^5 + 7132448*(q-9)^6 + 350528*(q-9)^7 + 10048*(q-9)^8 + 128*(q-9)^9
theorem d6_r1_last_0_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r1c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_last_0_1 q*(upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r1c0 q 6))=n_d6_r1_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_last_0_1,n_d6_r1_last_0_1]
    ring
  have hn:0<n_d6_r1_last_0_1 q := by unfold n_d6_r1_last_0_1; positivity
  have hd:0<d_d6_r1_last_0_1 q := by unfold d_d6_r1_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_last_1_0 (q:ℝ):ℝ := 1359537041 + 1323495674*(q-9) + 562763111*(q-9)^2 + 136625480*(q-9)^3 + 20721980*(q-9)^4 + 2010912*(q-9)^5 + 121936*(q-9)^6 + 4224*(q-9)^7 + 64*(q-9)^8
private def d_d6_r1_last_1_0 (q:ℝ):ℝ := 37262727108 + 38480463288*(q-9) + 17659562328*(q-9)^2 + 4727078208*(q-9)^3 + 813348068*(q-9)^4 + 93287848*(q-9)^5 + 7132448*(q-9)^6 + 350528*(q-9)^7 + 10048*(q-9)^8 + 128*(q-9)^9
theorem d6_r1_last_1_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r1c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_last_1_0 q*(upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r1c0 q 6))=n_d6_r1_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_last_1_0,n_d6_r1_last_1_0]
    ring
  have hn:0<n_d6_r1_last_1_0 q := by unfold n_d6_r1_last_1_0; positivity
  have hd:0<d_d6_r1_last_1_0 q := by unfold d_d6_r1_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_last_1_1 (q:ℝ):ℝ := 1442437336 + 1392348063*(q-9) + 587701190*(q-9)^2 + 141686874*(q-9)^3 + 21340100*(q-9)^4 + 2056192*(q-9)^5 + 123776*(q-9)^6 + 4256*(q-9)^7 + 64*(q-9)^8
private def d_d6_r1_last_1_1 (q:ℝ):ℝ := 1035075753 + 953893341*(q-9) + 384555249*(q-9)^2 + 88579367*(q-9)^3 + 12750850*(q-9)^4 + 1174568*(q-9)^5 + 67616*(q-9)^6 + 2224*(q-9)^7 + 32*(q-9)^8
theorem d6_r1_last_1_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r1c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_last_1_1 q*(upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r1c0 q 6))=n_d6_r1_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_last_1_1,n_d6_r1_last_1_1]
    ring
  have hn:0<n_d6_r1_last_1_1 q := by unfold n_d6_r1_last_1_1; positivity
  have hd:0<d_d6_r1_last_1_1 q := by unfold d_d6_r1_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link0_0_0 (q:ℝ):ℝ := 2240040089 + 2166045947*(q-9) + 911832747*(q-9)^2 + 218722117*(q-9)^3 + 32743206*(q-9)^4 + 3135288*(q-9)^5 + 187616*(q-9)^6 + 6416*(q-9)^7 + 96*(q-9)^8
private def d_d6_r1_link0_0_0 (q:ℝ):ℝ := 335364543972 + 383586896700*(q-9) + 197416524240*(q-9)^2 + 60203266200*(q-9)^3 + 12047210820*(q-9)^4 + 1652938700*(q-9)^5 + 157479880*(q-9)^6 + 10287200*(q-9)^7 + 440960*(q-9)^8 + 11200*(q-9)^9 + 128*(q-9)^10
theorem d6_r1_link0_0_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c0 q 6) - lowerV q (r1c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link0_0_0 q*(upperV q (r1c0 q 6) - lowerV q (r1c1 q 6))=n_d6_r1_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link0_0_0,n_d6_r1_link0_0_0]
    ring
  have hn:0<n_d6_r1_link0_0_0 q := by unfold n_d6_r1_link0_0_0; positivity
  have hd:0<d_d6_r1_link0_0_0 q := by unfold d_d6_r1_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link0_0_1 (q:ℝ):ℝ := 245238163840 + 289268099184*(q-9) + 153539402923*(q-9)^2 + 48294757767*(q-9)^3 + 9969208331*(q-9)^4 + 1411172790*(q-9)^5 + 138725456*(q-9)^6 + 9351840*(q-9)^7 + 413744*(q-9)^8 + 10848*(q-9)^9 + 128*(q-9)^10
private def d_d6_r1_link0_0_1 (q:ℝ):ℝ := 167682271986 + 191793448350*(q-9) + 98708262120*(q-9)^2 + 30101633100*(q-9)^3 + 6023605410*(q-9)^4 + 826469350*(q-9)^5 + 78739940*(q-9)^6 + 5143600*(q-9)^7 + 220480*(q-9)^8 + 5600*(q-9)^9 + 64*(q-9)^10
theorem d6_r1_link0_0_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c0 q 6) - lowerV q (r1c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link0_0_1 q*(upperS q (r1c0 q 6) - lowerV q (r1c1 q 6))=n_d6_r1_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link0_0_1,n_d6_r1_link0_0_1]
    ring
  have hn:0<n_d6_r1_link0_0_1 q := by unfold n_d6_r1_link0_0_1; positivity
  have hd:0<d_d6_r1_link0_0_1 q := by unfold d_d6_r1_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link0_1_0 (q:ℝ):ℝ := 135253361 + 108588254*(q-9) + 37094913*(q-9)^2 + 7004858*(q-9)^3 + 790840*(q-9)^4 + 53424*(q-9)^5 + 2000*(q-9)^6 + 32*(q-9)^7
private def d_d6_r1_link0_1_0 (q:ℝ):ℝ := 18631363554 + 19240231644*(q-9) + 8829781164*(q-9)^2 + 2363539104*(q-9)^3 + 406674034*(q-9)^4 + 46643924*(q-9)^5 + 3566224*(q-9)^6 + 175264*(q-9)^7 + 5024*(q-9)^8 + 64*(q-9)^9
theorem d6_r1_link0_1_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c0 q 6) - lowerS q (r1c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link0_1_0 q*(upperV q (r1c0 q 6) - lowerS q (r1c1 q 6))=n_d6_r1_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link0_1_0,n_d6_r1_link0_1_0]
    ring
  have hn:0<n_d6_r1_link0_1_0 q := by unfold n_d6_r1_link0_1_0; positivity
  have hd:0<d_d6_r1_link0_1_0 q := by unfold d_d6_r1_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link0_1_1 (q:ℝ):ℝ := 54518983121 + 58230696066*(q-9) + 27646795775*(q-9)^2 + 7658252768*(q-9)^3 + 1363962836*(q-9)^4 + 161976752*(q-9)^5 + 12825488*(q-9)^6 + 652928*(q-9)^7 + 19392*(q-9)^8 + 256*(q-9)^9
private def d_d6_r1_link0_1_1 (q:ℝ):ℝ := 37262727108 + 38480463288*(q-9) + 17659562328*(q-9)^2 + 4727078208*(q-9)^3 + 813348068*(q-9)^4 + 93287848*(q-9)^5 + 7132448*(q-9)^6 + 350528*(q-9)^7 + 10048*(q-9)^8 + 128*(q-9)^9
theorem d6_r1_link0_1_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c0 q 6) - lowerS q (r1c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link0_1_1 q*(upperS q (r1c0 q 6) - lowerS q (r1c1 q 6))=n_d6_r1_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link0_1_1,n_d6_r1_link0_1_1]
    ring
  have hn:0<n_d6_r1_link0_1_1 q := by unfold n_d6_r1_link0_1_1; positivity
  have hd:0<d_d6_r1_link0_1_1 q := by unfold d_d6_r1_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link1_0_0 (q:ℝ):ℝ := 9461063290 + 9164761950*(q-9) + 3867267180*(q-9)^2 + 930145597*(q-9)^3 + 139649906*(q-9)^4 + 13414376*(q-9)^5 + 805584*(q-9)^6 + 27664*(q-9)^7 + 416*(q-9)^8
private def d_d6_r1_link1_0_0 (q:ℝ):ℝ := 1089934767909 + 1246657414275*(q-9) + 641603703780*(q-9)^2 + 195660615150*(q-9)^3 + 39153435165*(q-9)^4 + 5372050775*(q-9)^5 + 511809610*(q-9)^6 + 33433400*(q-9)^7 + 1433120*(q-9)^8 + 36400*(q-9)^9 + 416*(q-9)^10
theorem d6_r1_link1_0_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c1 q 6) - lowerV q (r1c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link1_0_0 q*(upperV q (r1c1 q 6) - lowerV q (r1c2 q 6))=n_d6_r1_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link1_0_0,n_d6_r1_link1_0_0]
    ring
  have hn:0<n_d6_r1_link1_0_0 q := by unfold n_d6_r1_link1_0_0; positivity
  have hd:0<d_d6_r1_link1_0_0 q := by unfold d_d6_r1_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link1_0_1 (q:ℝ):ℝ := 731113570979 + 779645911289*(q-9) + 369334560661*(q-9)^2 + 102025399063*(q-9)^3 + 18113190522*(q-9)^4 + 2143349368*(q-9)^5 + 169047840*(q-9)^6 + 8569392*(q-9)^7 + 253344*(q-9)^8 + 3328*(q-9)^9
private def d_d6_r1_link1_0_1 (q:ℝ):ℝ := 4359739071636 + 4986629657100*(q-9) + 2566414815120*(q-9)^2 + 782642460600*(q-9)^3 + 156613740660*(q-9)^4 + 21488203100*(q-9)^5 + 2047238440*(q-9)^6 + 133733600*(q-9)^7 + 5732480*(q-9)^8 + 145600*(q-9)^9 + 1664*(q-9)^10
theorem d6_r1_link1_0_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c1 q 6) - lowerV q (r1c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link1_0_1 q*(upperS q (r1c1 q 6) - lowerV q (r1c2 q 6))=n_d6_r1_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link1_0_1,n_d6_r1_link1_0_1]
    ring
  have hn:0<n_d6_r1_link1_0_1 q := by unfold n_d6_r1_link1_0_1; positivity
  have hd:0<d_d6_r1_link1_0_1 q := by unfold d_d6_r1_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link1_1_0 (q:ℝ):ℝ := 758025540557 + 804447138155*(q-9) + 379332997135*(q-9)^2 + 104328462605*(q-9)^3 + 18444712622*(q-9)^4 + 2173888136*(q-9)^5 + 170805856*(q-9)^6 + 8627216*(q-9)^7 + 254176*(q-9)^8 + 3328*(q-9)^9
private def d_d6_r1_link1_1_0 (q:ℝ):ℝ := 4359739071636 + 4986629657100*(q-9) + 2566414815120*(q-9)^2 + 782642460600*(q-9)^3 + 156613740660*(q-9)^4 + 21488203100*(q-9)^5 + 2047238440*(q-9)^6 + 133733600*(q-9)^7 + 5732480*(q-9)^8 + 145600*(q-9)^9 + 1664*(q-9)^10
theorem d6_r1_link1_1_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c1 q 6) - lowerS q (r1c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link1_1_0 q*(upperV q (r1c1 q 6) - lowerS q (r1c2 q 6))=n_d6_r1_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link1_1_0,n_d6_r1_link1_1_0]
    ring
  have hn:0<n_d6_r1_link1_1_0 q := by unfold n_d6_r1_link1_1_0; positivity
  have hd:0<d_d6_r1_link1_1_0 q := by unfold d_d6_r1_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link1_1_1 (q:ℝ):ℝ := 40313746066 + 38504972705*(q-9) + 16088294396*(q-9)^2 + 3841113936*(q-9)^3 + 573190216*(q-9)^4 + 54744976*(q-9)^5 + 3268096*(q-9)^6 + 111488*(q-9)^7 + 1664*(q-9)^8
private def d_d6_r1_link1_1_1 (q:ℝ):ℝ := 121103863101 + 125061505686*(q-9) + 57393577566*(q-9)^2 + 15363004176*(q-9)^3 + 2643381221*(q-9)^4 + 303185506*(q-9)^5 + 23180456*(q-9)^6 + 1139216*(q-9)^7 + 32656*(q-9)^8 + 416*(q-9)^9
theorem d6_r1_link1_1_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c1 q 6) - lowerS q (r1c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link1_1_1 q*(upperS q (r1c1 q 6) - lowerS q (r1c2 q 6))=n_d6_r1_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link1_1_1,n_d6_r1_link1_1_1]
    ring
  have hn:0<n_d6_r1_link1_1_1 q := by unfold n_d6_r1_link1_1_1; positivity
  have hd:0<d_d6_r1_link1_1_1 q := by unfold d_d6_r1_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link2_0_0 (q:ℝ):ℝ := 6293749936 + 6634894278*(q-9) + 3000166202*(q-9)^2 + 764743481*(q-9)^3 + 120677010*(q-9)^4 + 12105160*(q-9)^5 + 755248*(q-9)^6 + 26832*(q-9)^7 + 416*(q-9)^8
private def d_d6_r1_link2_0_0 (q:ℝ):ℝ := 1089934767909 + 1246657414275*(q-9) + 641603703780*(q-9)^2 + 195660615150*(q-9)^3 + 39153435165*(q-9)^4 + 5372050775*(q-9)^5 + 511809610*(q-9)^6 + 33433400*(q-9)^7 + 1433120*(q-9)^8 + 36400*(q-9)^9 + 416*(q-9)^10
theorem d6_r1_link2_0_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c2 q 6) - lowerV q (r1c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link2_0_0 q*(upperV q (r1c2 q 6) - lowerV q (r1c3 q 6))=n_d6_r1_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link2_0_0,n_d6_r1_link2_0_0]
    ring
  have hn:0<n_d6_r1_link2_0_0 q := by unfold n_d6_r1_link2_0_0; positivity
  have hd:0<d_d6_r1_link2_0_0 q := by unfold d_d6_r1_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link2_0_1 (q:ℝ):ℝ := 791795483 + 2505991757*(q-9) + 1651906869*(q-9)^2 + 516127371*(q-9)^3 + 92707130*(q-9)^4 + 10186184*(q-9)^5 + 680992*(q-9)^6 + 25584*(q-9)^7 + 416*(q-9)^8
private def d_d6_r1_link2_0_1 (q:ℝ):ℝ := 4359739071636 + 4986629657100*(q-9) + 2566414815120*(q-9)^2 + 782642460600*(q-9)^3 + 156613740660*(q-9)^4 + 21488203100*(q-9)^5 + 2047238440*(q-9)^6 + 133733600*(q-9)^7 + 5732480*(q-9)^8 + 145600*(q-9)^9 + 1664*(q-9)^10
theorem d6_r1_link2_0_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c2 q 6) - lowerV q (r1c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link2_0_1 q*(upperS q (r1c2 q 6) - lowerV q (r1c3 q 6))=n_d6_r1_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link2_0_1,n_d6_r1_link2_0_1]
    ring
  have hn:0<n_d6_r1_link2_0_1 q := by unfold n_d6_r1_link2_0_1; positivity
  have hd:0<d_d6_r1_link2_0_1 q := by unfold d_d6_r1_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link2_1_0 (q:ℝ):ℝ := 697512785669 + 749572104407*(q-9) + 357551051639*(q-9)^2 + 99385482137*(q-9)^3 + 17743364518*(q-9)^4 + 2110183720*(q-9)^5 + 167189152*(q-9)^6 + 8509904*(q-9)^7 + 252512*(q-9)^8 + 3328*(q-9)^9
private def d_d6_r1_link2_1_0 (q:ℝ):ℝ := 4359739071636 + 4986629657100*(q-9) + 2566414815120*(q-9)^2 + 782642460600*(q-9)^3 + 156613740660*(q-9)^4 + 21488203100*(q-9)^5 + 2047238440*(q-9)^6 + 133733600*(q-9)^7 + 5732480*(q-9)^8 + 145600*(q-9)^9 + 1664*(q-9)^10
theorem d6_r1_link2_1_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c2 q 6) - lowerS q (r1c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link2_1_0 q*(upperV q (r1c2 q 6) - lowerS q (r1c3 q 6))=n_d6_r1_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link2_1_0,n_d6_r1_link2_1_0]
    ring
  have hn:0<n_d6_r1_link2_1_0 q := by unfold n_d6_r1_link2_1_0; positivity
  have hd:0<d_d6_r1_link2_1_0 q := by unfold d_d6_r1_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link2_1_1 (q:ℝ):ℝ := 18698043928 + 18076287315*(q-9) + 7636031790*(q-9)^2 + 1841625234*(q-9)^3 + 277412852*(q-9)^4 + 26730496*(q-9)^5 + 1609088*(q-9)^6 + 55328*(q-9)^7 + 832*(q-9)^8
private def d_d6_r1_link2_1_1 (q:ℝ):ℝ := 121103863101 + 125061505686*(q-9) + 57393577566*(q-9)^2 + 15363004176*(q-9)^3 + 2643381221*(q-9)^4 + 303185506*(q-9)^5 + 23180456*(q-9)^6 + 1139216*(q-9)^7 + 32656*(q-9)^8 + 416*(q-9)^9
theorem d6_r1_link2_1_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c2 q 6) - lowerS q (r1c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link2_1_1 q*(upperS q (r1c2 q 6) - lowerS q (r1c3 q 6))=n_d6_r1_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link2_1_1,n_d6_r1_link2_1_1]
    ring
  have hn:0<n_d6_r1_link2_1_1 q := by unfold n_d6_r1_link2_1_1; positivity
  have hd:0<d_d6_r1_link2_1_1 q := by unfold d_d6_r1_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link3_0_0 (q:ℝ):ℝ := 48635296955 + 47261554817*(q-9) + 19965448453*(q-9)^2 + 4797499375*(q-9)^3 + 718163650*(q-9)^4 + 68653736*(q-9)^5 + 4096352*(q-9)^6 + 139568*(q-9)^7 + 2080*(q-9)^8
private def d_d6_r1_link3_0_0 (q:ℝ):ℝ := 4359739071636 + 4986629657100*(q-9) + 2566414815120*(q-9)^2 + 782642460600*(q-9)^3 + 156613740660*(q-9)^4 + 21488203100*(q-9)^5 + 2047238440*(q-9)^6 + 133733600*(q-9)^7 + 5732480*(q-9)^8 + 145600*(q-9)^9 + 1664*(q-9)^10
theorem d6_r1_link3_0_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c3 q 6) - lowerV q (r1c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link3_0_0 q*(upperV q (r1c3 q 6) - lowerV q (r1c4 q 6))=n_d6_r1_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link3_0_0,n_d6_r1_link3_0_0]
    ring
  have hn:0<n_d6_r1_link3_0_0 q := by unfold n_d6_r1_link3_0_0; positivity
  have hd:0<d_d6_r1_link3_0_0 q := by unfold d_d6_r1_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link3_0_1 (q:ℝ):ℝ := 4005310787 + 3331828386*(q-9) + 1181476407*(q-9)^2 + 231837334*(q-9)^3 + 27219144*(q-9)^4 + 1913808*(q-9)^5 + 74672*(q-9)^6 + 1248*(q-9)^7
private def d_d6_r1_link3_0_1 (q:ℝ):ℝ := 242207726202 + 250123011372*(q-9) + 114787155132*(q-9)^2 + 30726008352*(q-9)^3 + 5286762442*(q-9)^4 + 606371012*(q-9)^5 + 46360912*(q-9)^6 + 2278432*(q-9)^7 + 65312*(q-9)^8 + 832*(q-9)^9
theorem d6_r1_link3_0_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c3 q 6) - lowerV q (r1c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link3_0_1 q*(upperS q (r1c3 q 6) - lowerV q (r1c4 q 6))=n_d6_r1_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link3_0_1,n_d6_r1_link3_0_1]
    ring
  have hn:0<n_d6_r1_link3_0_1 q := by unfold n_d6_r1_link3_0_1; positivity
  have hd:0<d_d6_r1_link3_0_1 q := by unfold d_d6_r1_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link3_1_0 (q:ℝ):ℝ := 3211309502608 + 3782437381578*(q-9) + 2005067267607*(q-9)^2 + 629960438669*(q-9)^3 + 129911720339*(q-9)^4 + 18374463150*(q-9)^5 + 1805138608*(q-9)^6 + 121630912*(q-9)^7 + 5379504*(q-9)^8 + 141024*(q-9)^9 + 1664*(q-9)^10
private def d_d6_r1_link3_1_0 (q:ℝ):ℝ := 2179869535818 + 2493314828550*(q-9) + 1283207407560*(q-9)^2 + 391321230300*(q-9)^3 + 78306870330*(q-9)^4 + 10744101550*(q-9)^5 + 1023619220*(q-9)^6 + 66866800*(q-9)^7 + 2866240*(q-9)^8 + 72800*(q-9)^9 + 832*(q-9)^10
theorem d6_r1_link3_1_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c3 q 6) - lowerS q (r1c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link3_1_0 q*(upperV q (r1c3 q 6) - lowerS q (r1c4 q 6))=n_d6_r1_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link3_1_0,n_d6_r1_link3_1_0]
    ring
  have hn:0<n_d6_r1_link3_1_0 q := by unfold n_d6_r1_link3_1_0; positivity
  have hd:0<d_d6_r1_link3_1_0 q := by unfold d_d6_r1_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link3_1_1 (q:ℝ):ℝ := 716231033603 + 763262856362*(q-9) + 361648495833*(q-9)^2 + 100001211884*(q-9)^3 + 17784187156*(q-9)^4 + 2109441360*(q-9)^5 + 166879024*(q-9)^6 + 8490560*(q-9)^7 + 252096*(q-9)^8 + 3328*(q-9)^9
private def d_d6_r1_link3_1_1 (q:ℝ):ℝ := 484415452404 + 500246022744*(q-9) + 229574310264*(q-9)^2 + 61452016704*(q-9)^3 + 10573524884*(q-9)^4 + 1212742024*(q-9)^5 + 92721824*(q-9)^6 + 4556864*(q-9)^7 + 130624*(q-9)^8 + 1664*(q-9)^9
theorem d6_r1_link3_1_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c3 q 6) - lowerS q (r1c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link3_1_1 q*(upperS q (r1c3 q 6) - lowerS q (r1c4 q 6))=n_d6_r1_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link3_1_1,n_d6_r1_link3_1_1]
    ring
  have hn:0<n_d6_r1_link3_1_1 q := by unfold n_d6_r1_link3_1_1; positivity
  have hd:0<d_d6_r1_link3_1_1 q := by unfold d_d6_r1_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link4_0_0 (q:ℝ):ℝ := 14526345347 + 14704891610*(q-9) + 6460213033*(q-9)^2 + 1612625380*(q-9)^3 + 250558108*(q-9)^4 + 24836864*(q-9)^5 + 1534832*(q-9)^6 + 54080*(q-9)^7 + 832*(q-9)^8
private def d_d6_r1_link4_0_0 (q:ℝ):ℝ := 484415452404 + 500246022744*(q-9) + 229574310264*(q-9)^2 + 61452016704*(q-9)^3 + 10573524884*(q-9)^4 + 1212742024*(q-9)^5 + 92721824*(q-9)^6 + 4556864*(q-9)^7 + 130624*(q-9)^8 + 1664*(q-9)^9
theorem d6_r1_link4_0_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c4 q 6) - lowerV q (r1c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link4_0_0 q*(upperV q (r1c4 q 6) - lowerV q (r1c5 q 6))=n_d6_r1_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link4_0_0,n_d6_r1_link4_0_0]
    ring
  have hn:0<n_d6_r1_link4_0_0 q := by unfold n_d6_r1_link4_0_0; positivity
  have hd:0<d_d6_r1_link4_0_0 q := by unfold d_d6_r1_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link4_0_1 (q:ℝ):ℝ := 116889803 + 90356523*(q-9) + 28284858*(q-9)^2 + 4641784*(q-9)^3 + 424320*(q-9)^4 + 20592*(q-9)^5 + 416*(q-9)^6
private def d_d6_r1_link4_0_1 (q:ℝ):ℝ := 26911969578 + 24801226866*(q-9) + 9998436474*(q-9)^2 + 2303063542*(q-9)^3 + 331522100*(q-9)^4 + 30538768*(q-9)^5 + 1758016*(q-9)^6 + 57824*(q-9)^7 + 832*(q-9)^8
theorem d6_r1_link4_0_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c4 q 6) - lowerV q (r1c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link4_0_1 q*(upperS q (r1c4 q 6) - lowerV q (r1c5 q 6))=n_d6_r1_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link4_0_1,n_d6_r1_link4_0_1]
    ring
  have hn:0<n_d6_r1_link4_0_1 q := by unfold n_d6_r1_link4_0_1; positivity
  have hd:0<d_d6_r1_link4_0_1 q := by unfold d_d6_r1_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link4_1_0 (q:ℝ):ℝ := 6280862175296 + 7419657207696*(q-9) + 3944234940465*(q-9)^2 + 1242524530938*(q-9)^3 + 256878214965*(q-9)^4 + 36417193306*(q-9)^5 + 3585414248*(q-9)^6 + 242066032*(q-9)^7 + 10725520*(q-9)^8 + 281632*(q-9)^9 + 3328*(q-9)^10
private def d_d6_r1_link4_1_0 (q:ℝ):ℝ := 484415452404 + 500246022744*(q-9) + 229574310264*(q-9)^2 + 61452016704*(q-9)^3 + 10573524884*(q-9)^4 + 1212742024*(q-9)^5 + 92721824*(q-9)^6 + 4556864*(q-9)^7 + 130624*(q-9)^8 + 1664*(q-9)^9
theorem d6_r1_link4_1_0 {q:ℝ} (hq:9≤q) : 0 < upperV q (r1c4 q 6) - lowerS q (r1c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link4_1_0 q*(upperV q (r1c4 q 6) - lowerS q (r1c5 q 6))=n_d6_r1_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link4_1_0,n_d6_r1_link4_1_0]
    ring
  have hn:0<n_d6_r1_link4_1_0 q := by unfold n_d6_r1_link4_1_0; positivity
  have hd:0<d_d6_r1_link4_1_0 q := by unfold d_d6_r1_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r1_link4_1_1 (q:ℝ):ℝ := 696493316267 + 745591021871*(q-9) + 354763727339*(q-9)^2 + 98476477783*(q-9)^3 + 17574233378*(q-9)^4 + 2091038040*(q-9)^5 + 165876672*(q-9)^6 + 8459568*(q-9)^7 + 251680*(q-9)^8 + 3328*(q-9)^9
private def d_d6_r1_link4_1_1 (q:ℝ):ℝ := 53823939156 + 49602453732*(q-9) + 19996872948*(q-9)^2 + 4606127084*(q-9)^3 + 663044200*(q-9)^4 + 61077536*(q-9)^5 + 3516032*(q-9)^6 + 115648*(q-9)^7 + 1664*(q-9)^8
theorem d6_r1_link4_1_1 {q:ℝ} (hq:9≤q) : 0 < upperS q (r1c4 q 6) - lowerS q (r1c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-9 := by linarith
  have he:d_d6_r1_link4_1_1 q*(upperS q (r1c4 q 6) - lowerS q (r1c5 q 6))=n_d6_r1_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r1_link4_1_1,n_d6_r1_link4_1_1]
    ring
  have hn:0<n_d6_r1_link4_1_1 q := by unfold n_d6_r1_link4_1_1; positivity
  have hd:0<d_d6_r1_link4_1_1 q := by unfold d_d6_r1_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d6_r1_start_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_start_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_finish_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_finish_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r1_link4_1_1
