import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d4_r1_start_0 (q:ℝ):ℝ := 1779791031306431 + 130042436597826*(q-97) + 4071927940004*(q-97)^2 + 70830291872*(q-97)^3 + 739207651*(q-97)^4 + 4628530*(q-97)^5 + 16100*(q-97)^6 + 24*(q-97)^7
private def d_d4_r1_start_0 (q:ℝ):ℝ := 244393746154758528 + 20221593855131140*(q-97) + 732011541085480*(q-97)^2 + 15141943369896*(q-97)^3 + 195760253184*(q-97)^4 + 1619744772*(q-97)^5 + 8376216*(q-97)^6 + 24752*(q-97)^7 + 32*(q-97)^8
theorem d4_r1_start_0 {q:ℝ} (hq:97≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)))=n_d4_r1_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_start_0,n_d4_r1_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_start_0 q := by unfold n_d4_r1_start_0; positivity
  have hd:0<d_d4_r1_start_0 q := by unfold d_d4_r1_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_start_1 (q:ℝ):ℝ := 597476952564095 + 43610232177860*(q-97) + 1364138649514*(q-97)^2 + 23704791130*(q-97)^3 + 247141309*(q-97)^4 + 1545918*(q-97)^5 + 5372*(q-97)^6 + 8*(q-97)^7
private def d_d4_r1_start_1 (q:ℝ):ℝ := 2519523156234624 + 182495574215428*(q-97) + 5665113060516*(q-97)^2 + 97699281540*(q-97)^3 + 1010937852*(q-97)^4 + 6276360*(q-97)^5 + 21648*(q-97)^6 + 32*(q-97)^7
theorem d4_r1_start_1 {q:ℝ} (hq:97≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)))=n_d4_r1_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_start_1,n_d4_r1_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_start_1 q := by unfold n_d4_r1_start_1; positivity
  have hd:0<d_d4_r1_start_1 q := by unfold d_d4_r1_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_finish_0 (q:ℝ):ℝ := 55724436668917645 + 4052614226134484*(q-97) + 126312196049106*(q-97)^2 + 2187157818454*(q-97)^3 + 22722892639*(q-97)^4 + 141643242*(q-97)^5 + 490516*(q-97)^6 + 728*(q-97)^7
private def d_d4_r1_finish_0 (q:ℝ):ℝ := 32753801031050112 + 2372442464800564*(q-97) + 73646469786708*(q-97)^2 + 1270090660020*(q-97)^3 + 13142192076*(q-97)^4 + 81592680*(q-97)^5 + 281424*(q-97)^6 + 416*(q-97)^7
theorem d4_r1_finish_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_finish_0 q*(upperV q (r1c5 q 4))=n_d4_r1_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_finish_0,n_d4_r1_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_finish_0 q := by unfold n_d4_r1_finish_0; positivity
  have hd:0<d_d4_r1_finish_0 q := by unfold d_d4_r1_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_finish_1 (q:ℝ):ℝ := 498657022091725 + 31059266603130*(q-97) + 806057400779*(q-97)^2 + 11156716368*(q-97)^3 + 86861320*(q-97)^4 + 360672*(q-97)^5 + 624*(q-97)^6
private def d_d4_r1_finish_1 (q:ℝ):ℝ := 337668051866496 + 20977055803444*(q-97) + 542983649312*(q-97)^2 + 7495948564*(q-97)^3 + 58208696*(q-97)^4 + 241072*(q-97)^5 + 416*(q-97)^6
theorem d4_r1_finish_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_finish_1 q*(upperS q (r1c5 q 4))=n_d4_r1_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_finish_1,n_d4_r1_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_finish_1 q := by unfold n_d4_r1_finish_1; positivity
  have hd:0<d_d4_r1_finish_1 q := by unfold d_d4_r1_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_first_0_0 (q:ℝ):ℝ := 6226214576872 + 389549197174*(q-97) + 10154779018*(q-97)^2 + 141175685*(q-97)^3 + 1103966*(q-97)^4 + 4604*(q-97)^5 + 8*(q-97)^6
private def d_d4_r1_first_0_0 (q:ℝ):ℝ := 636442047278017 + 46030796005258*(q-97) + 1426792596522*(q-97)^2 + 24569721312*(q-97)^3 + 253857729*(q-97)^4 + 1573734*(q-97)^5 + 5420*(q-97)^6 + 8*(q-97)^7
theorem d4_r1_first_0_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r1_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_first_0_0,n_d4_r1_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_first_0_0 q := by unfold n_d4_r1_first_0_0; positivity
  have hd:0<d_d4_r1_first_0_0 q := by unfold d_d4_r1_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_first_0_1 (q:ℝ):ℝ := 4376228257131231 + 317325939212246*(q-97) + 9861234702784*(q-97)^2 + 170247765264*(q-97)^3 + 1763517239*(q-97)^4 + 10960394*(q-97)^5 + 37844*(q-97)^6 + 56*(q-97)^7
private def d_d4_r1_first_0_1 (q:ℝ):ℝ := 2545768189112068 + 184123184021032*(q-97) + 5707170386088*(q-97)^2 + 98278885248*(q-97)^3 + 1015430916*(q-97)^4 + 6294936*(q-97)^5 + 21680*(q-97)^6 + 32*(q-97)^7
theorem d4_r1_first_0_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r1_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_first_0_1,n_d4_r1_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_first_0_1 q := by unfold n_d4_r1_first_0_1; positivity
  have hd:0<d_d4_r1_first_0_1 q := by unfold d_d4_r1_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_first_1_0 (q:ℝ):ℝ := 584091573689825 + 42782763114718*(q-97) + 1342825801772*(q-97)^2 + 23412033380*(q-97)^3 + 244879401*(q-97)^4 + 1536598*(q-97)^5 + 5356*(q-97)^6 + 8*(q-97)^7
private def d_d4_r1_first_1_0 (q:ℝ):ℝ := 2545768189112068 + 184123184021032*(q-97) + 5707170386088*(q-97)^2 + 98278885248*(q-97)^3 + 1015430916*(q-97)^4 + 6294936*(q-97)^5 + 21680*(q-97)^6 + 32*(q-97)^7
theorem d4_r1_first_1_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r1_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_first_1_0,n_d4_r1_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_first_1_0 q := by unfold n_d4_r1_first_1_0; positivity
  have hd:0<d_d4_r1_first_1_0 q := by unfold d_d4_r1_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_first_1_1 (q:ℝ):ℝ := 12720141681736 + 792963759823*(q-97) + 20596872034*(q-97)^2 + 285328886*(q-97)^3 + 2223364*(q-97)^4 + 9240*(q-97)^5 + 16*(q-97)^6
private def d_d4_r1_first_1_1 (q:ℝ):ℝ := 6561258219361 + 406902451401*(q-97) + 10514331393*(q-97)^2 + 144900927*(q-97)^3 + 1123266*(q-97)^4 + 4644*(q-97)^5 + 8*(q-97)^6
theorem d4_r1_first_1_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r1_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_first_1_1,n_d4_r1_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_first_1_1 q := by unfold n_d4_r1_first_1_1; positivity
  have hd:0<d_d4_r1_first_1_1 q := by unfold d_d4_r1_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_last_0_0 (q:ℝ):ℝ := 6226214576872 + 389549197174*(q-97) + 10154779018*(q-97)^2 + 141175685*(q-97)^3 + 1103966*(q-97)^4 + 4604*(q-97)^5 + 8*(q-97)^6
private def d_d4_r1_last_0_0 (q:ℝ):ℝ := 636442047278017 + 46030796005258*(q-97) + 1426792596522*(q-97)^2 + 24569721312*(q-97)^3 + 253857729*(q-97)^4 + 1573734*(q-97)^5 + 5420*(q-97)^6 + 8*(q-97)^7
theorem d4_r1_last_0_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r1c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_last_0_0 q*(upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r1c0 q 4))=n_d4_r1_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_last_0_0,n_d4_r1_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_last_0_0 q := by unfold n_d4_r1_last_0_0; positivity
  have hd:0<d_d4_r1_last_0_0 q := by unfold d_d4_r1_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_last_0_1 (q:ℝ):ℝ := 4947666498751455 + 359319188492430*(q-97) + 11183535028609*(q-97)^2 + 193375209936*(q-97)^3 + 2006177120*(q-97)^4 + 12487760*(q-97)^5 + 43184*(q-97)^6 + 64*(q-97)^7
private def d_d4_r1_last_0_1 (q:ℝ):ℝ := 2545768189112068 + 184123184021032*(q-97) + 5707170386088*(q-97)^2 + 98278885248*(q-97)^3 + 1015430916*(q-97)^4 + 6294936*(q-97)^5 + 21680*(q-97)^6 + 32*(q-97)^7
theorem d4_r1_last_0_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r1c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_last_0_1 q*(upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r1c0 q 4))=n_d4_r1_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_last_0_1,n_d4_r1_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_last_0_1 q := by unfold n_d4_r1_last_0_1; positivity
  have hd:0<d_d4_r1_last_0_1 q := by unfold d_d4_r1_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_last_1_0 (q:ℝ):ℝ := 12653332069601 + 789513834534*(q-97) + 20525475947*(q-97)^2 + 284588708*(q-97)^3 + 2219520*(q-97)^4 + 9232*(q-97)^5 + 16*(q-97)^6
private def d_d4_r1_last_1_0 (q:ℝ):ℝ := 2545768189112068 + 184123184021032*(q-97) + 5707170386088*(q-97)^2 + 98278885248*(q-97)^3 + 1015430916*(q-97)^4 + 6294936*(q-97)^5 + 21680*(q-97)^6 + 32*(q-97)^7
theorem d4_r1_last_1_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r1c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_last_1_0 q*(upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r1c0 q 4))=n_d4_r1_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_last_1_0,n_d4_r1_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_last_1_0 q := by unfold n_d4_r1_last_1_0; positivity
  have hd:0<d_d4_r1_last_1_0 q := by unfold d_d4_r1_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_last_1_1 (q:ℝ):ℝ := 12720141681736 + 792963759823*(q-97) + 20596872034*(q-97)^2 + 285328886*(q-97)^3 + 2223364*(q-97)^4 + 9240*(q-97)^5 + 16*(q-97)^6
private def d_d4_r1_last_1_1 (q:ℝ):ℝ := 6561258219361 + 406902451401*(q-97) + 10514331393*(q-97)^2 + 144900927*(q-97)^3 + 1123266*(q-97)^4 + 4644*(q-97)^5 + 8*(q-97)^6
theorem d4_r1_last_1_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r1c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_last_1_1 q*(upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r1c0 q 4))=n_d4_r1_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_last_1_1,n_d4_r1_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_last_1_1 q := by unfold n_d4_r1_last_1_1; positivity
  have hd:0<d_d4_r1_last_1_1 q := by unfold d_d4_r1_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link0_0_0 (q:ℝ):ℝ := 19026387999041 + 1187934241991*(q-97) + 30890188915*(q-97)^2 + 428209053*(q-97)^3 + 3337542*(q-97)^4 + 13868*(q-97)^5 + 24*(q-97)^6
private def d_d4_r1_link0_0_0 (q:ℝ):ℝ := 246939514343870596 + 20405717039152172*(q-97) + 737718711471568*(q-97)^2 + 15240222255144*(q-97)^3 + 196775684100*(q-97)^4 + 1626039708*(q-97)^5 + 8397896*(q-97)^6 + 24784*(q-97)^7 + 32*(q-97)^8
theorem d4_r1_link0_0_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c0 q 4) - lowerV q (r1c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link0_0_0 q*(upperV q (r1c0 q 4) - lowerV q (r1c1 q 4))=n_d4_r1_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link0_0_0,n_d4_r1_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link0_0_0 q := by unfold n_d4_r1_link0_0_0; positivity
  have hd:0<d_d4_r1_link0_0_0 q := by unfold d_d4_r1_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link0_0_1 (q:ℝ):ℝ := 240023214333649232 + 19904630672081792*(q-97) + 722159919234627*(q-97)^2 + 14971831300571*(q-97)^3 + 193997812211*(q-97)^4 + 1608788926*(q-97)^5 + 8338380*(q-97)^6 + 24696*(q-97)^7 + 32*(q-97)^8
private def d_d4_r1_link0_0_1 (q:ℝ):ℝ := 123469757171935298 + 10202858519576086*(q-97) + 368859355735784*(q-97)^2 + 7620111127572*(q-97)^3 + 98387842050*(q-97)^4 + 813019854*(q-97)^5 + 4198948*(q-97)^6 + 12392*(q-97)^7 + 16*(q-97)^8
theorem d4_r1_link0_0_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c0 q 4) - lowerV q (r1c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link0_0_1 q*(upperS q (r1c0 q 4) - lowerV q (r1c1 q 4))=n_d4_r1_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link0_0_1,n_d4_r1_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link0_0_1 q := by unfold n_d4_r1_link0_0_1; positivity
  have hd:0<d_d4_r1_link0_0_1 q := by unfold d_d4_r1_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link0_1_0 (q:ℝ):ℝ := 68394217233 + 3535400890*(q-97) + 73029589*(q-97)^2 + 753550*(q-97)^3 + 3884*(q-97)^4 + 8*(q-97)^5
private def d_d4_r1_link0_1_0 (q:ℝ):ℝ := 1272884094556034 + 92061592010516*(q-97) + 2853585193044*(q-97)^2 + 49139442624*(q-97)^3 + 507715458*(q-97)^4 + 3147468*(q-97)^5 + 10840*(q-97)^6 + 16*(q-97)^7
theorem d4_r1_link0_1_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c0 q 4) - lowerS q (r1c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link0_1_0 q*(upperV q (r1c0 q 4) - lowerS q (r1c1 q 4))=n_d4_r1_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link0_1_0,n_d4_r1_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link0_1_0 q := by unfold n_d4_r1_link0_1_0; positivity
  have hd:0<d_d4_r1_link0_1_0 q := by unfold d_d4_r1_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link0_1_1 (q:ℝ):ℝ := 4948872894406625 + 359381682182702*(q-97) + 11184829944739*(q-97)^2 + 193388625724*(q-97)^3 + 2006246616*(q-97)^4 + 12487904*(q-97)^5 + 43184*(q-97)^6 + 64*(q-97)^7
private def d_d4_r1_link0_1_1 (q:ℝ):ℝ := 2545768189112068 + 184123184021032*(q-97) + 5707170386088*(q-97)^2 + 98278885248*(q-97)^3 + 1015430916*(q-97)^4 + 6294936*(q-97)^5 + 21680*(q-97)^6 + 32*(q-97)^7
theorem d4_r1_link0_1_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c0 q 4) - lowerS q (r1c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link0_1_1 q*(upperS q (r1c0 q 4) - lowerS q (r1c1 q 4))=n_d4_r1_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link0_1_1,n_d4_r1_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link0_1_1 q := by unfold n_d4_r1_link0_1_1; positivity
  have hd:0<d_d4_r1_link0_1_1 q := by unfold d_d4_r1_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link1_0_0 (q:ℝ):ℝ := 73780869569702 + 4697309934318*(q-97) + 124495231324*(q-97)^2 + 1758275189*(q-97)^3 + 13957130*(q-97)^4 + 59044*(q-97)^5 + 104*(q-97)^6
private def d_d4_r1_link1_0_0 (q:ℝ):ℝ := 802553421617579437 + 66318580377244559*(q-97) + 2397585812282596*(q-97)^2 + 49530722329218*(q-97)^3 + 639520973325*(q-97)^4 + 5284629051*(q-97)^5 + 27293162*(q-97)^6 + 80548*(q-97)^7 + 104*(q-97)^8
theorem d4_r1_link1_0_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c1 q 4) - lowerV q (r1c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link1_0_0 q*(upperV q (r1c1 q 4) - lowerV q (r1c2 q 4))=n_d4_r1_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link1_0_0,n_d4_r1_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link1_0_0 q := by unfold n_d4_r1_link1_0_0; positivity
  have hd:0<d_d4_r1_link1_0_0 q := by unfold d_d4_r1_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link1_0_1 (q:ℝ):ℝ := 64544275842950251 + 4685414923738397*(q-97) + 145763125525261*(q-97)^2 + 2519191655727*(q-97)^3 + 26122381370*(q-97)^4 + 162518452*(q-97)^5 + 561704*(q-97)^6 + 832*(q-97)^7
private def d_d4_r1_link1_0_1 (q:ℝ):ℝ := 3210213686470317748 + 265274321508978236*(q-97) + 9590343249130384*(q-97)^2 + 198122889316872*(q-97)^3 + 2558083893300*(q-97)^4 + 21138516204*(q-97)^5 + 109172648*(q-97)^6 + 322192*(q-97)^7 + 416*(q-97)^8
theorem d4_r1_link1_0_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c1 q 4) - lowerV q (r1c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link1_0_1 q*(upperS q (r1c1 q 4) - lowerV q (r1c2 q 4))=n_d4_r1_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link1_0_1,n_d4_r1_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link1_0_1 q := by unfold n_d4_r1_link1_0_1; positivity
  have hd:0<d_d4_r1_link1_0_1 q := by unfold d_d4_r1_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link1_1_0 (q:ℝ):ℝ := 64714868556653637 + 4695994387474823*(q-97) + 146036498141479*(q-97)^2 + 2522959079829*(q-97)^3 + 26151586286*(q-97)^4 + 162639196*(q-97)^5 + 561912*(q-97)^6 + 832*(q-97)^7
private def d_d4_r1_link1_1_0 (q:ℝ):ℝ := 3210213686470317748 + 265274321508978236*(q-97) + 9590343249130384*(q-97)^2 + 198122889316872*(q-97)^3 + 2558083893300*(q-97)^4 + 21138516204*(q-97)^5 + 109172648*(q-97)^6 + 322192*(q-97)^7 + 416*(q-97)^8
theorem d4_r1_link1_1_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c1 q 4) - lowerS q (r1c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link1_1_0 q*(upperV q (r1c1 q 4) - lowerS q (r1c2 q 4))=n_d4_r1_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link1_1_0,n_d4_r1_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link1_1_0 q := by unfold n_d4_r1_link1_1_0; positivity
  have hd:0<d_d4_r1_link1_1_0 q := by unfold d_d4_r1_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link1_1_1 (q:ℝ):ℝ := 332381497219910 + 20703850728341*(q-97) + 537335669660*(q-97)^2 + 7437564320*(q-97)^3 + 57906912*(q-97)^4 + 240448*(q-97)^5 + 416*(q-97)^6
private def d_d4_r1_link1_1_1 (q:ℝ):ℝ := 8273746614614221 + 598400348068354*(q-97) + 18548303754786*(q-97)^2 + 319406377056*(q-97)^3 + 3300150477*(q-97)^4 + 20458542*(q-97)^5 + 70460*(q-97)^6 + 104*(q-97)^7
theorem d4_r1_link1_1_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c1 q 4) - lowerS q (r1c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link1_1_1 q*(upperS q (r1c1 q 4) - lowerS q (r1c2 q 4))=n_d4_r1_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link1_1_1,n_d4_r1_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link1_1_1 q := by unfold n_d4_r1_link1_1_1; positivity
  have hd:0<d_d4_r1_link1_1_1 q := by unfold d_d4_r1_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link2_0_0 (q:ℝ):ℝ := 63495395570768 + 4164808299446*(q-97) + 113467913226*(q-97)^2 + 1644097497*(q-97)^3 + 13366038*(q-97)^4 + 57820*(q-97)^5 + 104*(q-97)^6
private def d_d4_r1_link2_0_0 (q:ℝ):ℝ := 802553421617579437 + 66318580377244559*(q-97) + 2397585812282596*(q-97)^2 + 49530722329218*(q-97)^3 + 639520973325*(q-97)^4 + 5284629051*(q-97)^5 + 27293162*(q-97)^6 + 80548*(q-97)^7 + 104*(q-97)^8
theorem d4_r1_link2_0_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c2 q 4) - lowerV q (r1c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link2_0_0 q*(upperV q (r1c2 q 4) - lowerV q (r1c3 q 4))=n_d4_r1_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link2_0_0,n_d4_r1_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link2_0_0 q := by unfold n_d4_r1_link2_0_0; positivity
  have hd:0<d_d4_r1_link2_0_0 q := by unfold d_d4_r1_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link2_0_1 (q:ℝ):ℝ := 8536040453779 + 1331155008113*(q-97) + 55027627389*(q-97)^2 + 1041470611*(q-97)^3 + 10258938*(q-97)^4 + 51412*(q-97)^5 + 104*(q-97)^6
private def d_d4_r1_link2_0_1 (q:ℝ):ℝ := 3210213686470317748 + 265274321508978236*(q-97) + 9590343249130384*(q-97)^2 + 198122889316872*(q-97)^3 + 2558083893300*(q-97)^4 + 21138516204*(q-97)^5 + 109172648*(q-97)^6 + 322192*(q-97)^7 + 416*(q-97)^8
theorem d4_r1_link2_0_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c2 q 4) - lowerV q (r1c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link2_0_1 q*(upperS q (r1c2 q 4) - lowerV q (r1c3 q 4))=n_d4_r1_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link2_0_1,n_d4_r1_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link2_0_1 q := by unfold n_d4_r1_link2_0_1; positivity
  have hd:0<d_d4_r1_link2_0_1 q := by unfold d_d4_r1_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link2_1_0 (q:ℝ):ℝ := 64336058608791405 + 4672887325131891*(q-97) + 145449405219775*(q-97)^2 + 2515006420497*(q-97)^3 + 26091013222*(q-97)^4 + 162393228*(q-97)^5 + 561496*(q-97)^6 + 832*(q-97)^7
private def d_d4_r1_link2_1_0 (q:ℝ):ℝ := 3210213686470317748 + 265274321508978236*(q-97) + 9590343249130384*(q-97)^2 + 198122889316872*(q-97)^3 + 2558083893300*(q-97)^4 + 21138516204*(q-97)^5 + 109172648*(q-97)^6 + 322192*(q-97)^7 + 416*(q-97)^8
theorem d4_r1_link2_1_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c2 q 4) - lowerS q (r1c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link2_1_0 q*(upperV q (r1c2 q 4) - lowerS q (r1c3 q 4))=n_d4_r1_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link2_1_0,n_d4_r1_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link2_1_0 q := by unfold n_d4_r1_link2_1_0; positivity
  have hd:0<d_d4_r1_link2_1_0 q := by unfold d_d4_r1_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link2_1_1 (q:ℝ):ℝ := 165181992440624 + 10301111539123*(q-97) + 267644626386*(q-97)^2 + 3708487102*(q-97)^3 + 28901700*(q-97)^4 + 120120*(q-97)^5 + 208*(q-97)^6
private def d_d4_r1_link2_1_1 (q:ℝ):ℝ := 8273746614614221 + 598400348068354*(q-97) + 18548303754786*(q-97)^2 + 319406377056*(q-97)^3 + 3300150477*(q-97)^4 + 20458542*(q-97)^5 + 70460*(q-97)^6 + 104*(q-97)^7
theorem d4_r1_link2_1_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c2 q 4) - lowerS q (r1c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link2_1_1 q*(upperS q (r1c2 q 4) - lowerS q (r1c3 q 4))=n_d4_r1_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link2_1_1,n_d4_r1_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link2_1_1 q := by unfold n_d4_r1_link2_1_1; positivity
  have hd:0<d_d4_r1_link2_1_1 q := by unfold d_d4_r1_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link3_0_0 (q:ℝ):ℝ := 346204092320275 + 22308210811557*(q-97) + 598011276701*(q-97)^2 + 8537419175*(q-97)^3 + 68467634*(q-97)^4 + 292484*(q-97)^5 + 520*(q-97)^6
private def d_d4_r1_link3_0_0 (q:ℝ):ℝ := 3210213686470317748 + 265274321508978236*(q-97) + 9590343249130384*(q-97)^2 + 198122889316872*(q-97)^3 + 2558083893300*(q-97)^4 + 21138516204*(q-97)^5 + 109172648*(q-97)^6 + 322192*(q-97)^7 + 416*(q-97)^8
theorem d4_r1_link3_0_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c3 q 4) - lowerV q (r1c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link3_0_0 q*(upperV q (r1c3 q 4) - lowerV q (r1c4 q 4))=n_d4_r1_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link3_0_0,n_d4_r1_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link3_0_0 q := by unfold n_d4_r1_link3_0_0; positivity
  have hd:0<d_d4_r1_link3_0_0 q := by unfold d_d4_r1_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link3_0_1 (q:ℝ):ℝ := 2259930939987 + 120810961574*(q-97) + 2580046275*(q-97)^2 + 27517298*(q-97)^3 + 146580*(q-97)^4 + 312*(q-97)^5
private def d_d4_r1_link3_0_1 (q:ℝ):ℝ := 16547493229228442 + 1196800696136708*(q-97) + 37096607509572*(q-97)^2 + 638812754112*(q-97)^3 + 6600300954*(q-97)^4 + 40917084*(q-97)^5 + 140920*(q-97)^6 + 208*(q-97)^7
theorem d4_r1_link3_0_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c3 q 4) - lowerV q (r1c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link3_0_1 q*(upperS q (r1c3 q 4) - lowerV q (r1c4 q 4))=n_d4_r1_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link3_0_1,n_d4_r1_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link3_0_1 q := by unfold n_d4_r1_link3_0_1; positivity
  have hd:0<d_d4_r1_link3_0_1 q := by unfold d_d4_r1_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link3_1_0 (q:ℝ):ℝ := 3120436513218458080 + 258768921001764346*(q-97) + 9388313855768663*(q-97)^2 + 194637175970217*(q-97)^3 + 2521998700995*(q-97)^4 + 20914372510*(q-97)^5 + 108399148*(q-97)^6 + 321048*(q-97)^7 + 416*(q-97)^8
private def d_d4_r1_link3_1_0 (q:ℝ):ℝ := 1605106843235158874 + 132637160754489118*(q-97) + 4795171624565192*(q-97)^2 + 99061444658436*(q-97)^3 + 1279041946650*(q-97)^4 + 10569258102*(q-97)^5 + 54586324*(q-97)^6 + 161096*(q-97)^7 + 208*(q-97)^8
theorem d4_r1_link3_1_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c3 q 4) - lowerS q (r1c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link3_1_0 q*(upperV q (r1c3 q 4) - lowerS q (r1c4 q 4))=n_d4_r1_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link3_1_0,n_d4_r1_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link3_1_0 q := by unfold n_d4_r1_link3_1_0; positivity
  have hd:0<d_d4_r1_link3_1_0 q := by unfold d_d4_r1_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link3_1_1 (q:ℝ):ℝ := 64339847927288179 + 4672202505709838*(q-97) + 145407931396405*(q-97)^2 + 2514107026528*(q-97)^3 + 26081498752*(q-97)^4 + 162343376*(q-97)^5 + 561392*(q-97)^6 + 832*(q-97)^7
private def d_d4_r1_link3_1_1 (q:ℝ):ℝ := 33094986458456884 + 2393601392273416*(q-97) + 74193215019144*(q-97)^2 + 1277625508224*(q-97)^3 + 13200601908*(q-97)^4 + 81834168*(q-97)^5 + 281840*(q-97)^6 + 416*(q-97)^7
theorem d4_r1_link3_1_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c3 q 4) - lowerS q (r1c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link3_1_1 q*(upperS q (r1c3 q 4) - lowerS q (r1c4 q 4))=n_d4_r1_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link3_1_1,n_d4_r1_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link3_1_1 q := by unfold n_d4_r1_link3_1_1; positivity
  have hd:0<d_d4_r1_link3_1_1 q := by unfold d_d4_r1_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link4_0_0 (q:ℝ):ℝ := 162031389033331 + 10143576114238*(q-97) + 264496743045*(q-97)^2 + 3677067608*(q-97)^3 + 28745064*(q-97)^4 + 119808*(q-97)^5 + 208*(q-97)^6
private def d_d4_r1_link4_0_0 (q:ℝ):ℝ := 33094986458456884 + 2393601392273416*(q-97) + 74193215019144*(q-97)^2 + 1277625508224*(q-97)^3 + 13200601908*(q-97)^4 + 81834168*(q-97)^5 + 281840*(q-97)^6 + 416*(q-97)^7
theorem d4_r1_link4_0_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c4 q 4) - lowerV q (r1c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link4_0_0 q*(upperV q (r1c4 q 4) - lowerV q (r1c5 q 4))=n_d4_r1_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link4_0_0,n_d4_r1_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link4_0_0 q := by unfold n_d4_r1_link4_0_0; positivity
  have hd:0<d_d4_r1_link4_0_0 q := by unfold d_d4_r1_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link4_0_1 (q:ℝ):ℝ := 5169382323 + 254758303*(q-97) + 4583058*(q-97)^2 + 35924*(q-97)^3 + 104*(q-97)^4
private def d_d4_r1_link4_0_1 (q:ℝ):ℝ := 170592713703386 + 10579463736426*(q-97) + 273372616218*(q-97)^2 + 3767424102*(q-97)^3 + 29204916*(q-97)^4 + 120744*(q-97)^5 + 208*(q-97)^6
theorem d4_r1_link4_0_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c4 q 4) - lowerV q (r1c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link4_0_1 q*(upperS q (r1c4 q 4) - lowerV q (r1c5 q 4))=n_d4_r1_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link4_0_1,n_d4_r1_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link4_0_1 q := by unfold n_d4_r1_link4_0_1; positivity
  have hd:0<d_d4_r1_link4_0_1 q := by unfold d_d4_r1_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link4_1_0 (q:ℝ):ℝ := 6232500403475866688 + 516932566752631232*(q-97) + 18757882579556993*(q-97)^2 + 388951968923862*(q-97)^3 + 5040672131401*(q-97)^4 + 41808174174*(q-97)^5 + 216727628*(q-97)^6 + 641992*(q-97)^7 + 832*(q-97)^8
private def d_d4_r1_link4_1_0 (q:ℝ):ℝ := 33094986458456884 + 2393601392273416*(q-97) + 74193215019144*(q-97)^2 + 1277625508224*(q-97)^3 + 13200601908*(q-97)^4 + 81834168*(q-97)^5 + 281840*(q-97)^6 + 416*(q-97)^7
theorem d4_r1_link4_1_0 {q:ℝ} (hq:97≤q) : 0 < upperV q (r1c4 q 4) - lowerS q (r1c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link4_1_0 q*(upperV q (r1c4 q 4) - lowerS q (r1c5 q 4))=n_d4_r1_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link4_1_0,n_d4_r1_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link4_1_0 q := by unfold n_d4_r1_link4_1_0; positivity
  have hd:0<d_d4_r1_link4_1_0 q := by unfold d_d4_r1_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r1_link4_1_1 (q:ℝ):ℝ := 64250921391206227 + 4666717129352435*(q-97) + 145267034557643*(q-97)^2 + 2512178076639*(q-97)^3 + 26066653626*(q-97)^4 + 162282484*(q-97)^5 + 561288*(q-97)^6 + 832*(q-97)^7
private def d_d4_r1_link4_1_1 (q:ℝ):ℝ := 341185427406772 + 21158927472852*(q-97) + 546745232436*(q-97)^2 + 7534848204*(q-97)^3 + 58409832*(q-97)^4 + 241488*(q-97)^5 + 416*(q-97)^6
theorem d4_r1_link4_1_1 {q:ℝ} (hq:97≤q) : 0 < upperS q (r1c4 q 4) - lowerS q (r1c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-97 := by linarith
  have he:d_d4_r1_link4_1_1 q*(upperS q (r1c4 q 4) - lowerS q (r1c5 q 4))=n_d4_r1_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d4_r1_link4_1_1,n_d4_r1_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r1_link4_1_1 q := by unfold n_d4_r1_link4_1_1; positivity
  have hd:0<d_d4_r1_link4_1_1 q := by unfold d_d4_r1_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d4_r1_start_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_start_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_finish_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_finish_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r1_link4_1_1
