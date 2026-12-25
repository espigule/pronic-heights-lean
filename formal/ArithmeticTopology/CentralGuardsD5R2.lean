import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d5_r2_start_0 (q:ℝ):ℝ := 309723776066 + 148028642684*(q-18) + 30891648410*(q-18)^2 + 3677304404*(q-18)^3 + 273149667*(q-18)^4 + 12966248*(q-18)^5 + 384168*(q-18)^6 + 6496*(q-18)^7 + 48*(q-18)^8
private def d_d5_r2_start_0 (q:ℝ):ℝ := 10712013480000 + 5459026104000*(q-18) + 1236394303200*(q-18)^2 + 163341279360*(q-18)^3 + 13871702948*(q-18)^4 + 785331108*(q-18)^5 + 29639104*(q-18)^6 + 719072*(q-18)^7 + 10176*(q-18)^8 + 64*(q-18)^9
theorem d5_r2_start_0 {q:ℝ} (hq:18≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)))=n_d5_r2_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_start_0,n_d5_r2_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_start_0 q := by unfold n_d5_r2_start_0; positivity
  have hd:0<d_d5_r2_start_0 q := by unfold d_d5_r2_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_start_1 (q:ℝ):ℝ := 107823450962 + 51218923804*(q-18) + 10626404042*(q-18)^2 + 1257853874*(q-18)^3 + 92925713*(q-18)^4 + 4387848*(q-18)^5 + 129336*(q-18)^6 + 2176*(q-18)^7 + 16*(q-18)^8
private def d_d5_r2_start_1 (q:ℝ):ℝ := 595111860000 + 270217458000*(q-18) + 53676491400*(q-18)^2 + 6092488220*(q-18)^3 + 432178596*(q-18)^4 + 19619584*(q-18)^5 + 556640*(q-18)^6 + 9024*(q-18)^7 + 64*(q-18)^8
theorem d5_r2_start_1 {q:ℝ} (hq:18≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)))=n_d5_r2_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_start_1,n_d5_r2_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_start_1 q := by unfold n_d5_r2_start_1; positivity
  have hd:0<d_d5_r2_start_1 q := by unfold d_d5_r2_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_finish_0 (q:ℝ):ℝ := 11561761030778 + 5356114889972*(q-18) + 1085390198130*(q-18)^2 + 125666463062*(q-18)^3 + 9092247755*(q-18)^4 + 420962776*(q-18)^5 + 12179752*(q-18)^6 + 201344*(q-18)^7 + 1456*(q-18)^8
private def d_d5_r2_finish_0 (q:ℝ):ℝ := 7736454180000 + 3512826954000*(q-18) + 697794388200*(q-18)^2 + 79202346860*(q-18)^3 + 5618321748*(q-18)^4 + 255054592*(q-18)^5 + 7236320*(q-18)^6 + 117312*(q-18)^7 + 832*(q-18)^8
theorem d5_r2_finish_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_finish_0 q*(upperV q (r2c6 q 5))=n_d5_r2_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_finish_0,n_d5_r2_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_finish_0 q := by unfold n_d5_r2_finish_0; positivity
  have hd:0<d_d5_r2_finish_0 q := by unfold d_d5_r2_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_finish_1 (q:ℝ):ℝ := 590621358446 + 238394906932*(q-18) + 41232522961*(q-18)^2 + 3961379142*(q-18)^3 + 228319624*(q-18)^4 + 7894640*(q-18)^5 + 151632*(q-18)^6 + 1248*(q-18)^7
private def d_d5_r2_finish_1 (q:ℝ):ℝ := 429803010000 + 171279108000*(q-18) + 29250848900*(q-18)^2 + 2775083220*(q-18)^3 + 157957696*(q-18)^4 + 5394272*(q-18)^5 + 102336*(q-18)^6 + 832*(q-18)^7
theorem d5_r2_finish_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_finish_1 q*(upperS q (r2c6 q 5))=n_d5_r2_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_finish_1,n_d5_r2_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_finish_1 q := by unfold n_d5_r2_finish_1; positivity
  have hd:0<d_d5_r2_finish_1 q := by unfold d_d5_r2_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_first_0_0 (q:ℝ):ℝ := 6449709149 + 2670494629*(q-18) + 473309553*(q-18)^2 + 46555777*(q-18)^3 + 2745056*(q-18)^4 + 97032*(q-18)^5 + 1904*(q-18)^6 + 16*(q-18)^7
private def d_d5_r2_first_0_0 (q:ℝ):ℝ := 157529610000 + 71013348000*(q-18) + 14005013400*(q-18)^2 + 1578253320*(q-18)^3 + 111157201*(q-18)^4 + 5010328*(q-18)^5 + 141144*(q-18)^6 + 2272*(q-18)^7 + 16*(q-18)^8
theorem d5_r2_first_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r2_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_first_0_0,n_d5_r2_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_first_0_0 q := by unfold n_d5_r2_first_0_0; positivity
  have hd:0<d_d5_r2_first_0_0 q := by unfold d_d5_r2_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_first_0_1 (q:ℝ):ℝ := 996910297846 + 455313050016*(q-18) + 90964411662*(q-18)^2 + 10383060668*(q-18)^3 + 740611207*(q-18)^4 + 33803848*(q-18)^5 + 964168*(q-18)^6 + 15712*(q-18)^7 + 112*(q-18)^8
private def d_d5_r2_first_0_1 (q:ℝ):ℝ := 630118440000 + 284053392000*(q-18) + 56020053600*(q-18)^2 + 6313013280*(q-18)^3 + 444628804*(q-18)^4 + 20041312*(q-18)^5 + 564576*(q-18)^6 + 9088*(q-18)^7 + 64*(q-18)^8
theorem d5_r2_first_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r2_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_first_0_1,n_d5_r2_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_first_0_1 q := by unfold n_d5_r2_first_0_1; positivity
  have hd:0<d_d5_r2_first_0_1 q := by unfold d_d5_r2_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_first_1_0 (q:ℝ):ℝ := 88684027846 + 43729514016*(q-18) + 9371390362*(q-18)^2 + 1141122928*(q-18)^3 + 86417825*(q-18)^4 + 4170392*(q-18)^5 + 125304*(q-18)^6 + 2144*(q-18)^7 + 16*(q-18)^8
private def d_d5_r2_first_1_0 (q:ℝ):ℝ := 630118440000 + 284053392000*(q-18) + 56020053600*(q-18)^2 + 6313013280*(q-18)^3 + 444628804*(q-18)^4 + 20041312*(q-18)^5 + 564576*(q-18)^6 + 9088*(q-18)^7 + 64*(q-18)^8
theorem d5_r2_first_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r2_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_first_1_0,n_d5_r2_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_first_1_0 q := by unfold n_d5_r2_first_1_0; positivity
  have hd:0<d_d5_r2_first_1_0 q := by unfold d_d5_r2_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_first_1_1 (q:ℝ):ℝ := 14719381793 + 5965042477*(q-18) + 1035866582*(q-18)^2 + 99923530*(q-18)^3 + 5782704*(q-18)^4 + 200768*(q-18)^5 + 3872*(q-18)^6 + 32*(q-18)^7
private def d_d5_r2_first_1_1 (q:ℝ):ℝ := 8751645000 + 3458983500*(q-18) + 585890550*(q-18)^2 + 55131265*(q-18)^3 + 3112552*(q-18)^4 + 105432*(q-18)^5 + 1984*(q-18)^6 + 16*(q-18)^7
theorem d5_r2_first_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r2_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_first_1_1,n_d5_r2_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_first_1_1 q := by unfold n_d5_r2_first_1_1; positivity
  have hd:0<d_d5_r2_first_1_1 q := by unfold d_d5_r2_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_last_0_0 (q:ℝ):ℝ := 6449709149 + 2670494629*(q-18) + 473309553*(q-18)^2 + 46555777*(q-18)^3 + 2745056*(q-18)^4 + 97032*(q-18)^5 + 1904*(q-18)^6 + 16*(q-18)^7
private def d_d5_r2_last_0_0 (q:ℝ):ℝ := 157529610000 + 71013348000*(q-18) + 14005013400*(q-18)^2 + 1578253320*(q-18)^3 + 111157201*(q-18)^4 + 5010328*(q-18)^5 + 141144*(q-18)^6 + 2272*(q-18)^7 + 16*(q-18)^8
theorem d5_r2_last_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r2c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_last_0_0 q*(upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r2c0 q 5))=n_d5_r2_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_last_0_0,n_d5_r2_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_last_0_0 q := by unfold n_d5_r2_last_0_0; positivity
  have hd:0<d_d5_r2_last_0_0 q := by unfold d_d5_r2_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_last_0_1 (q:ℝ):ℝ := 1063033837846 + 489929124516*(q-18) + 98758371262*(q-18)^2 + 11372512873*(q-18)^3 + 818279376*(q-18)^4 + 37671384*(q-18)^5 + 1083648*(q-18)^6 + 17808*(q-18)^7 + 128*(q-18)^8
private def d_d5_r2_last_0_1 (q:ℝ):ℝ := 630118440000 + 284053392000*(q-18) + 56020053600*(q-18)^2 + 6313013280*(q-18)^3 + 444628804*(q-18)^4 + 20041312*(q-18)^5 + 564576*(q-18)^6 + 9088*(q-18)^7 + 64*(q-18)^8
theorem d5_r2_last_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r2c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_last_0_1 q*(upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r2c0 q 5))=n_d5_r2_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_last_0_1,n_d5_r2_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_last_0_1 q := by unfold n_d5_r2_last_0_1; positivity
  have hd:0<d_d5_r2_last_0_1 q := by unfold d_d5_r2_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_last_1_0 (q:ℝ):ℝ := 22560487846 + 9113439516*(q-18) + 1577430762*(q-18)^2 + 151670723*(q-18)^3 + 8749656*(q-18)^4 + 302856*(q-18)^5 + 5824*(q-18)^6 + 48*(q-18)^7
private def d_d5_r2_last_1_0 (q:ℝ):ℝ := 630118440000 + 284053392000*(q-18) + 56020053600*(q-18)^2 + 6313013280*(q-18)^3 + 444628804*(q-18)^4 + 20041312*(q-18)^5 + 564576*(q-18)^6 + 9088*(q-18)^7 + 64*(q-18)^8
theorem d5_r2_last_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r2c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_last_1_0 q*(upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r2c0 q 5))=n_d5_r2_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_last_1_0,n_d5_r2_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_last_1_0 q := by unfold n_d5_r2_last_1_0; positivity
  have hd:0<d_d5_r2_last_1_0 q := by unfold d_d5_r2_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_last_1_1 (q:ℝ):ℝ := 14719381793 + 5965042477*(q-18) + 1035866582*(q-18)^2 + 99923530*(q-18)^3 + 5782704*(q-18)^4 + 200768*(q-18)^5 + 3872*(q-18)^6 + 32*(q-18)^7
private def d_d5_r2_last_1_1 (q:ℝ):ℝ := 8751645000 + 3458983500*(q-18) + 585890550*(q-18)^2 + 55131265*(q-18)^3 + 3112552*(q-18)^4 + 105432*(q-18)^5 + 1984*(q-18)^6 + 16*(q-18)^7
theorem d5_r2_last_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r2c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_last_1_1 q*(upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r2c0 q 5))=n_d5_r2_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_last_1_1,n_d5_r2_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_last_1_1 q := by unfold n_d5_r2_last_1_1; positivity
  have hd:0<d_d5_r2_last_1_1 q := by unfold d_d5_r2_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link0_0_0 (q:ℝ):ℝ := 22255917478 + 9044761884*(q-18) + 1571624682*(q-18)^2 + 151452611*(q-18)^3 + 8746584*(q-18)^4 + 302856*(q-18)^5 + 5824*(q-18)^6 + 48*(q-18)^7
private def d_d5_r2_link0_0_0 (q:ℝ):ℝ := 11342131920000 + 5743079496000*(q-18) + 1292414356800*(q-18)^2 + 169654292640*(q-18)^3 + 14316331752*(q-18)^4 + 805372420*(q-18)^5 + 30203680*(q-18)^6 + 728160*(q-18)^7 + 10240*(q-18)^8 + 64*(q-18)^9
theorem d5_r2_link0_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c0 q 5) - lowerV q (r2c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link0_0_0 q*(upperV q (r2c0 q 5) - lowerV q (r2c1 q 5))=n_d5_r2_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link0_0_0,n_d5_r2_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link0_0_0 q := by unfold n_d5_r2_link0_0_0; positivity
  have hd:0<d_d5_r2_link0_0_0 q := by unfold d_d5_r2_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link0_0_1 (q:ℝ):ℝ := 19287597799978 + 9942945849134*(q-18) + 2278067656982*(q-18)^2 + 304462289651*(q-18)^3 + 26158599681*(q-18)^4 + 1498320200*(q-18)^5 + 57214296*(q-18)^6 + 1404496*(q-18)^7 + 20112*(q-18)^8 + 128*(q-18)^9
private def d_d5_r2_link0_0_1 (q:ℝ):ℝ := 11342131920000 + 5743079496000*(q-18) + 1292414356800*(q-18)^2 + 169654292640*(q-18)^3 + 14316331752*(q-18)^4 + 805372420*(q-18)^5 + 30203680*(q-18)^6 + 728160*(q-18)^7 + 10240*(q-18)^8 + 64*(q-18)^9
theorem d5_r2_link0_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c0 q 5) - lowerV q (r2c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link0_0_1 q*(upperS q (r2c0 q 5) - lowerV q (r2c1 q 5))=n_d5_r2_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link0_0_1,n_d5_r2_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link0_0_1 q := by unfold n_d5_r2_link0_0_1; positivity
  have hd:0<d_d5_r2_link0_0_1 q := by unfold d_d5_r2_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link0_1_0 (q:ℝ):ℝ := 528265798 + 178324758*(q-18) + 24976881*(q-18)^2 + 1859624*(q-18)^3 + 77688*(q-18)^4 + 1728*(q-18)^5 + 16*(q-18)^6
private def d_d5_r2_link0_1_0 (q:ℝ):ℝ := 315059220000 + 142026696000*(q-18) + 28010026800*(q-18)^2 + 3156506640*(q-18)^3 + 222314402*(q-18)^4 + 10020656*(q-18)^5 + 282288*(q-18)^6 + 4544*(q-18)^7 + 32*(q-18)^8
theorem d5_r2_link0_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c0 q 5) - lowerS q (r2c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link0_1_0 q*(upperV q (r2c0 q 5) - lowerS q (r2c1 q 5))=n_d5_r2_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link0_1_0,n_d5_r2_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link0_1_0 q := by unfold n_d5_r2_link0_1_0; positivity
  have hd:0<d_d5_r2_link0_1_0 q := by unfold d_d5_r2_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link0_1_1 (q:ℝ):ℝ := 1071353302846 + 492779111516*(q-18) + 99165152112*(q-18)^2 + 11403476953*(q-18)^3 + 819605120*(q-18)^4 + 37701656*(q-18)^5 + 1083936*(q-18)^6 + 17808*(q-18)^7 + 128*(q-18)^8
private def d_d5_r2_link0_1_1 (q:ℝ):ℝ := 630118440000 + 284053392000*(q-18) + 56020053600*(q-18)^2 + 6313013280*(q-18)^3 + 444628804*(q-18)^4 + 20041312*(q-18)^5 + 564576*(q-18)^6 + 9088*(q-18)^7 + 64*(q-18)^8
theorem d5_r2_link0_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c0 q 5) - lowerS q (r2c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link0_1_1 q*(upperS q (r2c0 q 5) - lowerS q (r2c1 q 5))=n_d5_r2_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link0_1_1,n_d5_r2_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link0_1_1 q := by unfold n_d5_r2_link0_1_1; positivity
  have hd:0<d_d5_r2_link0_1_1 q := by unfold d_d5_r2_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link1_0_0 (q:ℝ):ℝ := 92106485537 + 37816146889*(q-18) + 6630749687*(q-18)^2 + 644033661*(q-18)^3 + 37441760*(q-18)^4 + 1303440*(q-18)^5 + 25168*(q-18)^6 + 208*(q-18)^7
private def d_d5_r2_link1_0_0 (q:ℝ):ℝ := 36861928740000 + 18665008362000*(q-18) + 4200346659600*(q-18)^2 + 551376451080*(q-18)^3 + 46528078194*(q-18)^4 + 2617460365*(q-18)^5 + 98161960*(q-18)^6 + 2366520*(q-18)^7 + 33280*(q-18)^8 + 208*(q-18)^9
theorem d5_r2_link1_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c1 q 5) - lowerV q (r2c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link1_0_0 q*(upperV q (r2c1 q 5) - lowerV q (r2c2 q 5))=n_d5_r2_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link1_0_0,n_d5_r2_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link1_0_0 q := by unfold n_d5_r2_link1_0_0; positivity
  have hd:0<d_d5_r2_link1_0_0 q := by unfold d_d5_r2_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link1_0_1 (q:ℝ):ℝ := 14282283968398 + 6552756593556*(q-18) + 1315020577298*(q-18)^2 + 150772984809*(q-18)^3 + 10802613712*(q-18)^4 + 495290360*(q-18)^5 + 14191424*(q-18)^6 + 232336*(q-18)^7 + 1664*(q-18)^8
private def d_d5_r2_link1_0_1 (q:ℝ):ℝ := 147447714960000 + 74660033448000*(q-18) + 16801386638400*(q-18)^2 + 2205505804320*(q-18)^3 + 186112312776*(q-18)^4 + 10469841460*(q-18)^5 + 392647840*(q-18)^6 + 9466080*(q-18)^7 + 133120*(q-18)^8 + 832*(q-18)^9
theorem d5_r2_link1_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c1 q 5) - lowerV q (r2c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link1_0_1 q*(upperS q (r2c1 q 5) - lowerV q (r2c2 q 5))=n_d5_r2_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link1_0_1,n_d5_r2_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link1_0_1 q := by unfold n_d5_r2_link1_0_1; positivity
  have hd:0<d_d5_r2_link1_0_1 q := by unfold d_d5_r2_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link1_1_0 (q:ℝ):ℝ := 14509826738398 + 6642690164556*(q-18) + 1330253731598*(q-18)^2 + 152206397699*(q-18)^3 + 10883540064*(q-18)^4 + 498031592*(q-18)^5 + 14243008*(q-18)^6 + 232752*(q-18)^7 + 1664*(q-18)^8
private def d_d5_r2_link1_1_0 (q:ℝ):ℝ := 147447714960000 + 74660033448000*(q-18) + 16801386638400*(q-18)^2 + 2205505804320*(q-18)^3 + 186112312776*(q-18)^4 + 10469841460*(q-18)^5 + 392647840*(q-18)^6 + 9466080*(q-18)^7 + 133120*(q-18)^8 + 832*(q-18)^9
theorem d5_r2_link1_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c1 q 5) - lowerS q (r2c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link1_1_0 q*(upperV q (r2c1 q 5) - lowerS q (r2c2 q 5))=n_d5_r2_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link1_1_0,n_d5_r2_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link1_1_0 q := by unfold n_d5_r2_link1_1_0; positivity
  have hd:0<d_d5_r2_link1_1_0 q := by unfold d_d5_r2_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link1_1_1 (q:ℝ):ℝ := 394773399509 + 159237341285*(q-18) + 27525027014*(q-18)^2 + 2643099164*(q-18)^3 + 152277640*(q-18)^4 + 5263856*(q-18)^5 + 101088*(q-18)^6 + 832*(q-18)^7
private def d_d5_r2_link1_1_1 (q:ℝ):ℝ := 2047884930000 + 923173524000*(q-18) + 182065174200*(q-18)^2 + 20517293160*(q-18)^3 + 1445043613*(q-18)^4 + 65134264*(q-18)^5 + 1834872*(q-18)^6 + 29536*(q-18)^7 + 208*(q-18)^8
theorem d5_r2_link1_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c1 q 5) - lowerS q (r2c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link1_1_1 q*(upperS q (r2c1 q 5) - lowerS q (r2c2 q 5))=n_d5_r2_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link1_1_1,n_d5_r2_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link1_1_1 q := by unfold n_d5_r2_link1_1_1; positivity
  have hd:0<d_d5_r2_link1_1_1 q := by unfold d_d5_r2_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link2_0_0 (q:ℝ):ℝ := 76074075833 + 32551031905*(q-18) + 5911885245*(q-18)^2 + 591808525*(q-18)^3 + 35312768*(q-18)^4 + 1257272*(q-18)^5 + 24752*(q-18)^6 + 208*(q-18)^7
private def d_d5_r2_link2_0_0 (q:ℝ):ℝ := 36861928740000 + 18665008362000*(q-18) + 4200346659600*(q-18)^2 + 551376451080*(q-18)^3 + 46528078194*(q-18)^4 + 2617460365*(q-18)^5 + 98161960*(q-18)^6 + 2366520*(q-18)^7 + 33280*(q-18)^8 + 208*(q-18)^9
theorem d5_r2_link2_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c2 q 5) - lowerV q (r2c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link2_0_0 q*(upperV q (r2c2 q 5) - lowerV q (r2c3 q 5))=n_d5_r2_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link2_0_0,n_d5_r2_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link2_0_0 q := by unfold n_d5_r2_link2_0_0; positivity
  have hd:0<d_d5_r2_link2_0_0 q := by unfold d_d5_r2_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link2_0_1 (q:ℝ):ℝ := 34654999582 + 19879549620*(q-18) + 4308889830*(q-18)^2 + 484640205*(q-18)^3 + 31327336*(q-18)^4 + 1179320*(q-18)^5 + 24128*(q-18)^6 + 208*(q-18)^7
private def d_d5_r2_link2_0_1 (q:ℝ):ℝ := 147447714960000 + 74660033448000*(q-18) + 16801386638400*(q-18)^2 + 2205505804320*(q-18)^3 + 186112312776*(q-18)^4 + 10469841460*(q-18)^5 + 392647840*(q-18)^6 + 9466080*(q-18)^7 + 133120*(q-18)^8 + 832*(q-18)^9
theorem d5_r2_link2_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c2 q 5) - lowerV q (r2c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link2_0_1 q*(upperS q (r2c2 q 5) - lowerV q (r2c3 q 5))=n_d5_r2_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link2_0_1,n_d5_r2_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link2_0_1 q := by unfold n_d5_r2_link2_0_1; positivity
  have hd:0<d_d5_r2_link2_0_1 q := by unfold d_d5_r2_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link2_1_0 (q:ℝ):ℝ := 14015894089582 + 6450350596620*(q-18) + 1298127424930*(q-18)^2 + 149222413935*(q-18)^3 + 10717066400*(q-18)^4 + 492452648*(q-18)^5 + 14139008*(q-18)^6 + 231920*(q-18)^7 + 1664*(q-18)^8
private def d_d5_r2_link2_1_0 (q:ℝ):ℝ := 147447714960000 + 74660033448000*(q-18) + 16801386638400*(q-18)^2 + 2205505804320*(q-18)^3 + 186112312776*(q-18)^4 + 10469841460*(q-18)^5 + 392647840*(q-18)^6 + 9466080*(q-18)^7 + 133120*(q-18)^8 + 832*(q-18)^9
theorem d5_r2_link2_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c2 q 5) - lowerS q (r2c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link2_1_0 q*(upperV q (r2c2 q 5) - lowerS q (r2c3 q 5))=n_d5_r2_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link2_1_0,n_d5_r2_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link2_1_0 q := by unfold n_d5_r2_link2_1_0; positivity
  have hd:0<d_d5_r2_link2_1_0 q := by unfold d_d5_r2_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link2_1_1 (q:ℝ):ℝ := 190920177581 + 77449240393*(q-18) + 13458219614*(q-18)^2 + 1298707522*(q-18)^3 + 75171008*(q-18)^4 + 2609984*(q-18)^5 + 50336*(q-18)^6 + 416*(q-18)^7
private def d_d5_r2_link2_1_1 (q:ℝ):ℝ := 2047884930000 + 923173524000*(q-18) + 182065174200*(q-18)^2 + 20517293160*(q-18)^3 + 1445043613*(q-18)^4 + 65134264*(q-18)^5 + 1834872*(q-18)^6 + 29536*(q-18)^7 + 208*(q-18)^8
theorem d5_r2_link2_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c2 q 5) - lowerS q (r2c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link2_1_1 q*(upperS q (r2c2 q 5) - lowerS q (r2c3 q 5))=n_d5_r2_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link2_1_1,n_d5_r2_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link2_1_1 q := by unfold n_d5_r2_link2_1_1; positivity
  have hd:0<d_d5_r2_link2_1_1 q := by unfold d_d5_r2_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link3_0_0 (q:ℝ):ℝ := 464458009582 + 191158657620*(q-18) + 33559738730*(q-18)^2 + 3259723425*(q-18)^3 + 189285032*(q-18)^4 + 6573592*(q-18)^5 + 126464*(q-18)^6 + 1040*(q-18)^7
private def d_d5_r2_link3_0_0 (q:ℝ):ℝ := 147447714960000 + 74660033448000*(q-18) + 16801386638400*(q-18)^2 + 2205505804320*(q-18)^3 + 186112312776*(q-18)^4 + 10469841460*(q-18)^5 + 392647840*(q-18)^6 + 9466080*(q-18)^7 + 133120*(q-18)^8 + 832*(q-18)^9
theorem d5_r2_link3_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c3 q 5) - lowerV q (r2c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link3_0_0 q*(upperV q (r2c3 q 5) - lowerV q (r2c4 q 5))=n_d5_r2_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link3_0_0,n_d5_r2_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link3_0_0 q := by unfold n_d5_r2_link3_0_0; positivity
  have hd:0<d_d5_r2_link3_0_0 q := by unfold d_d5_r2_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link3_0_1 (q:ℝ):ℝ := 17350547662 + 6039224786*(q-18) + 872041303*(q-18)^2 + 66892504*(q-18)^3 + 2875944*(q-18)^4 + 65728*(q-18)^5 + 624*(q-18)^6
private def d_d5_r2_link3_0_1 (q:ℝ):ℝ := 4095769860000 + 1846347048000*(q-18) + 364130348400*(q-18)^2 + 41034586320*(q-18)^3 + 2890087226*(q-18)^4 + 130268528*(q-18)^5 + 3669744*(q-18)^6 + 59072*(q-18)^7 + 416*(q-18)^8
theorem d5_r2_link3_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c3 q 5) - lowerV q (r2c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link3_0_1 q*(upperS q (r2c3 q 5) - lowerV q (r2c4 q 5))=n_d5_r2_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link3_0_1,n_d5_r2_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link3_0_1 q := by unfold n_d5_r2_link3_0_1; positivity
  have hd:0<d_d5_r2_link3_0_1 q := by unfold d_d5_r2_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link3_1_0 (q:ℝ):ℝ := 255009672342082 + 131178219839870*(q-18) + 29992138507030*(q-18)^2 + 4000335191265*(q-18)^3 + 343027462519*(q-18)^4 + 19611067592*(q-18)^5 + 747506344*(q-18)^6 + 18317936*(q-18)^7 + 261872*(q-18)^8 + 1664*(q-18)^9
private def d_d5_r2_link3_1_0 (q:ℝ):ℝ := 147447714960000 + 74660033448000*(q-18) + 16801386638400*(q-18)^2 + 2205505804320*(q-18)^3 + 186112312776*(q-18)^4 + 10469841460*(q-18)^5 + 392647840*(q-18)^6 + 9466080*(q-18)^7 + 133120*(q-18)^8 + 832*(q-18)^9
theorem d5_r2_link3_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c3 q 5) - lowerS q (r2c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link3_1_0 q*(upperV q (r2c3 q 5) - lowerS q (r2c4 q 5))=n_d5_r2_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link3_1_0,n_d5_r2_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link3_1_0 q := by unfold n_d5_r2_link3_1_0; positivity
  have hd:0<d_d5_r2_link3_1_0 q := by unfold d_d5_r2_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link3_1_1 (q:ℝ):ℝ := 14176101891574 + 6503504026572*(q-18) + 1305474815456*(q-18)^2 + 149764048063*(q-18)^3 + 10739524912*(q-18)^4 + 492949288*(q-18)^5 + 14143584*(q-18)^6 + 231920*(q-18)^7 + 1664*(q-18)^8
private def d_d5_r2_link3_1_1 (q:ℝ):ℝ := 8191539720000 + 3692694096000*(q-18) + 728260696800*(q-18)^2 + 82069172640*(q-18)^3 + 5780174452*(q-18)^4 + 260537056*(q-18)^5 + 7339488*(q-18)^6 + 118144*(q-18)^7 + 832*(q-18)^8
theorem d5_r2_link3_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c3 q 5) - lowerS q (r2c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link3_1_1 q*(upperS q (r2c3 q 5) - lowerS q (r2c4 q 5))=n_d5_r2_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link3_1_1,n_d5_r2_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link3_1_1 q := by unfold n_d5_r2_link3_1_1; positivity
  have hd:0<d_d5_r2_link3_1_1 q := by unfold d_d5_r2_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link4_0_0 (q:ℝ):ℝ := 83469425081 + 34629463393*(q-18) + 6145507389*(q-18)^2 + 604936717*(q-18)^3 + 35681584*(q-18)^4 + 1261416*(q-18)^5 + 24752*(q-18)^6 + 208*(q-18)^7
private def d_d5_r2_link4_0_0 (q:ℝ):ℝ := 2047884930000 + 923173524000*(q-18) + 182065174200*(q-18)^2 + 20517293160*(q-18)^3 + 1445043613*(q-18)^4 + 65134264*(q-18)^5 + 1834872*(q-18)^6 + 29536*(q-18)^7 + 208*(q-18)^8
theorem d5_r2_link4_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c4 q 5) - lowerV q (r2c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link4_0_0 q*(upperV q (r2c4 q 5) - lowerV q (r2c5 q 5))=n_d5_r2_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link4_0_0,n_d5_r2_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link4_0_0 q := by unfold n_d5_r2_link4_0_0; positivity
  have hd:0<d_d5_r2_link4_0_0 q := by unfold d_d5_r2_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link4_0_1 (q:ℝ):ℝ := 64236396574 + 28193275572*(q-18) + 5243378406*(q-18)^2 + 537152973*(q-18)^3 + 32802600*(q-18)^4 + 1195896*(q-18)^5 + 24128*(q-18)^6 + 208*(q-18)^7
private def d_d5_r2_link4_0_1 (q:ℝ):ℝ := 8191539720000 + 3692694096000*(q-18) + 728260696800*(q-18)^2 + 82069172640*(q-18)^3 + 5780174452*(q-18)^4 + 260537056*(q-18)^5 + 7339488*(q-18)^6 + 118144*(q-18)^7 + 832*(q-18)^8
theorem d5_r2_link4_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c4 q 5) - lowerV q (r2c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link4_0_1 q*(upperS q (r2c4 q 5) - lowerV q (r2c5 q 5))=n_d5_r2_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link4_0_1,n_d5_r2_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link4_0_1 q := by unfold n_d5_r2_link4_0_1; positivity
  have hd:0<d_d5_r2_link4_0_1 q := by unfold d_d5_r2_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link4_1_0 (q:ℝ):ℝ := 14045475486574 + 6458664322572*(q-18) + 1299061913506*(q-18)^2 + 149274926703*(q-18)^3 + 10718541664*(q-18)^4 + 492469224*(q-18)^5 + 14139008*(q-18)^6 + 231920*(q-18)^7 + 1664*(q-18)^8
private def d_d5_r2_link4_1_0 (q:ℝ):ℝ := 8191539720000 + 3692694096000*(q-18) + 728260696800*(q-18)^2 + 82069172640*(q-18)^3 + 5780174452*(q-18)^4 + 260537056*(q-18)^5 + 7339488*(q-18)^6 + 118144*(q-18)^7 + 832*(q-18)^8
theorem d5_r2_link4_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c4 q 5) - lowerS q (r2c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link4_1_0 q*(upperV q (r2c4 q 5) - lowerS q (r2c5 q 5))=n_d5_r2_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link4_1_0,n_d5_r2_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link4_1_0 q := by unfold n_d5_r2_link4_1_0; positivity
  have hd:0<d_d5_r2_link4_1_0 q := by unfold d_d5_r2_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link4_1_1 (q:ℝ):ℝ := 191331030317 + 77541883657*(q-18) + 13466051774*(q-18)^2 + 1299001746*(q-18)^3 + 75175152*(q-18)^4 + 2609984*(q-18)^5 + 50336*(q-18)^6 + 416*(q-18)^7
private def d_d5_r2_link4_1_1 (q:ℝ):ℝ := 113771385000 + 44966785500*(q-18) + 7616577150*(q-18)^2 + 716706445*(q-18)^3 + 40463176*(q-18)^4 + 1370616*(q-18)^5 + 25792*(q-18)^6 + 208*(q-18)^7
theorem d5_r2_link4_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c4 q 5) - lowerS q (r2c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link4_1_1 q*(upperS q (r2c4 q 5) - lowerS q (r2c5 q 5))=n_d5_r2_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link4_1_1,n_d5_r2_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link4_1_1 q := by unfold n_d5_r2_link4_1_1; positivity
  have hd:0<d_d5_r2_link4_1_1 q := by unfold d_d5_r2_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link5_0_0 (q:ℝ):ℝ := 494039406574 + 199472383572*(q-18) + 34494227306*(q-18)^2 + 3312236193*(q-18)^3 + 190760296*(q-18)^4 + 6590168*(q-18)^5 + 126464*(q-18)^6 + 1040*(q-18)^7
private def d_d5_r2_link5_0_0 (q:ℝ):ℝ := 8191539720000 + 3692694096000*(q-18) + 728260696800*(q-18)^2 + 82069172640*(q-18)^3 + 5780174452*(q-18)^4 + 260537056*(q-18)^5 + 7339488*(q-18)^6 + 118144*(q-18)^7 + 832*(q-18)^8
theorem d5_r2_link5_0_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c5 q 5) - lowerV q (r2c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link5_0_0 q*(upperV q (r2c5 q 5) - lowerV q (r2c6 q 5))=n_d5_r2_link5_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link5_0_0,n_d5_r2_link5_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link5_0_0 q := by unfold n_d5_r2_link5_0_0; positivity
  have hd:0<d_d5_r2_link5_0_0 q := by unfold d_d5_r2_link5_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link5_0_1 (q:ℝ):ℝ := 18172253134 + 6224511314*(q-18) + 887705623*(q-18)^2 + 67480952*(q-18)^3 + 2884232*(q-18)^4 + 65728*(q-18)^5 + 624*(q-18)^6
private def d_d5_r2_link5_0_1 (q:ℝ):ℝ := 227542770000 + 89933571000*(q-18) + 15233154300*(q-18)^2 + 1433412890*(q-18)^3 + 80926352*(q-18)^4 + 2741232*(q-18)^5 + 51584*(q-18)^6 + 416*(q-18)^7
theorem d5_r2_link5_0_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c5 q 5) - lowerV q (r2c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link5_0_1 q*(upperS q (r2c5 q 5) - lowerV q (r2c6 q 5))=n_d5_r2_link5_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link5_0_1,n_d5_r2_link5_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link5_0_1 q := by unfold n_d5_r2_link5_0_1; positivity
  have hd:0<d_d5_r2_link5_0_1 q := by unfold d_d5_r2_link5_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link5_1_0 (q:ℝ):ℝ := 251171026649074 + 129430120088822*(q-18) + 29644175801506*(q-18)^2 + 3960786530603*(q-18)^3 + 340219776909*(q-18)^4 + 19483556872*(q-18)^5 + 743888184*(q-18)^6 + 18259280*(q-18)^7 + 261456*(q-18)^8 + 1664*(q-18)^9
private def d_d5_r2_link5_1_0 (q:ℝ):ℝ := 8191539720000 + 3692694096000*(q-18) + 728260696800*(q-18)^2 + 82069172640*(q-18)^3 + 5780174452*(q-18)^4 + 260537056*(q-18)^5 + 7339488*(q-18)^6 + 118144*(q-18)^7 + 832*(q-18)^8
theorem d5_r2_link5_1_0 {q:ℝ} (hq:18≤q) : 0 < upperV q (r2c5 q 5) - lowerS q (r2c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link5_1_0 q*(upperV q (r2c5 q 5) - lowerS q (r2c6 q 5))=n_d5_r2_link5_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link5_1_0,n_d5_r2_link5_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link5_1_0 q := by unfold n_d5_r2_link5_1_0; positivity
  have hd:0<d_d5_r2_link5_1_0 q := by unfold d_d5_r2_link5_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r2_link5_1_1 (q:ℝ):ℝ := 13962843797518 + 6418235045628*(q-18) + 1290880719646*(q-18)^2 + 148377683349*(q-18)^3 + 10660562640*(q-18)^4 + 490252152*(q-18)^5 + 14092416*(q-18)^6 + 231504*(q-18)^7 + 1664*(q-18)^8
private def d_d5_r2_link5_1_1 (q:ℝ):ℝ := 455085540000 + 179867142000*(q-18) + 30466308600*(q-18)^2 + 2866825780*(q-18)^3 + 161852704*(q-18)^4 + 5482464*(q-18)^5 + 103168*(q-18)^6 + 832*(q-18)^7
theorem d5_r2_link5_1_1 {q:ℝ} (hq:18≤q) : 0 < upperS q (r2c5 q 5) - lowerS q (r2c6 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-18 := by linarith
  have he:d_d5_r2_link5_1_1 q*(upperS q (r2c5 q 5) - lowerS q (r2c6 q 5))=n_d5_r2_link5_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,d_d5_r2_link5_1_1,n_d5_r2_link5_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r2_link5_1_1 q := by unfold n_d5_r2_link5_1_1; positivity
  have hd:0<d_d5_r2_link5_1_1 q := by unfold d_d5_r2_link5_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d5_r2_start_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_start_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_finish_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_finish_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link4_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link5_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link5_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link5_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r2_link5_1_1
