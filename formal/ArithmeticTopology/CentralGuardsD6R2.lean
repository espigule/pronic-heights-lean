import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d6_r2_start_0 (q:ℝ):ℝ := 30876139718 + 32368569112*(q-10) + 14939616134*(q-10)^2 + 3991228112*(q-10)^3 + 681034945*(q-10)^4 + 77044094*(q-10)^5 + 5782856*(q-10)^6 + 277872*(q-10)^7 + 7760*(q-10)^8 + 96*(q-10)^9
private def d_d6_r2_start_0 (q:ℝ):ℝ := 4*q^4*(q - 1)*(2*q - 1)^5
theorem d6_r2_start_0 {q:ℝ} (hq:10≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)))=n_d6_r2_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_start_0,n_d6_r2_start_0]
    ring
  have hn:0<n_d6_r2_start_0 q := by unfold n_d6_r2_start_0; positivity
  have hd:0<d_d6_r2_start_0 q := by unfold d_d6_r2_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_start_1 (q:ℝ):ℝ := 11292910838 + 11678939544*(q-10) + 5324584486*(q-10)^2 + 1406519754*(q-10)^3 + 237482919*(q-10)^4 + 26600634*(q-10)^5 + 1977912*(q-10)^6 + 94192*(q-10)^7 + 2608*(q-10)^8 + 32*(q-10)^9
private def d_d6_r2_start_1 (q:ℝ):ℝ := 4*q^3*(q - 1)*(2*q - 1)^5
theorem d6_r2_start_1 {q:ℝ} (hq:10≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)))=n_d6_r2_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_start_1,n_d6_r2_start_1]
    ring
  have hn:0<n_d6_r2_start_1 q := by unfold n_d6_r2_start_1; positivity
  have hd:0<d_d6_r2_start_1 q := by unfold d_d6_r2_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_finish_0 (q:ℝ):ℝ := 1508946089134 + 1463350568816*(q-10) + 630441184430*(q-10)^2 + 158369910374*(q-10)^3 + 25564588573*(q-10)^4 + 2750070622*(q-10)^5 + 197148328*(q-10)^6 + 9082320*(q-10)^7 + 243984*(q-10)^8 + 2912*(q-10)^9
private def d_d6_r2_finish_0 (q:ℝ):ℝ := 52*q^3*(q - 1)*(2*q - 1)^5
theorem d6_r2_finish_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_finish_0 q*(upperV q (r2c6 q 6))=n_d6_r2_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_finish_0,n_d6_r2_finish_0]
    ring
  have hn:0<n_d6_r2_finish_0 q := by unfold n_d6_r2_finish_0; positivity
  have hd:0<d_d6_r2_finish_0 q := by unfold d_d6_r2_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_finish_1 (q:ℝ):ℝ := 147476106634 + 126163720776*(q-10) + 47201398971*(q-10)^2 + 10087323796*(q-10)^3 + 1346856420*(q-10)^4 + 115051872*(q-10)^5 + 6140368*(q-10)^6 + 187200*(q-10)^7 + 2496*(q-10)^8
private def d_d6_r2_finish_1 (q:ℝ):ℝ := 52*q^2*(q - 1)*(2*q - 1)^5
theorem d6_r2_finish_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_finish_1 q*(upperS q (r2c6 q 6))=n_d6_r2_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_finish_1,n_d6_r2_finish_1]
    ring
  have hn:0<n_d6_r2_finish_1 q := by unfold n_d6_r2_finish_1; positivity
  have hd:0<d_d6_r2_finish_1 q := by unfold d_d6_r2_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_first_0_0 (q:ℝ):ℝ := 1357682351 + 1222553785*(q-10) + 479633285*(q-10)^2 + 107153573*(q-10)^3 + 14917090*(q-10)^4 + 1325528*(q-10)^5 + 73440*(q-10)^6 + 2320*(q-10)^7 + 32*(q-10)^8
private def d_d6_r2_first_0_0 (q:ℝ):ℝ := q^4*(2*q - 1)^5
theorem d6_r2_first_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r2_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_first_0_0,n_d6_r2_first_0_0]
    ring
  have hn:0<n_d6_r2_first_0_0 q := by unfold n_d6_r2_first_0_0; positivity
  have hd:0<d_d6_r2_first_0_0 q := by unfold d_d6_r2_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_first_0_1 (q:ℝ):ℝ := 143304873922 + 135762733612*(q-10) + 57139093802*(q-10)^2 + 14022428848*(q-10)^3 + 2211309053*(q-10)^4 + 232383846*(q-10)^5 + 16273896*(q-10)^6 + 732336*(q-10)^7 + 19216*(q-10)^8 + 224*(q-10)^9
private def d_d6_r2_first_0_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r2_first_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r2_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_first_0_1,n_d6_r2_first_0_1]
    ring
  have hn:0<n_d6_r2_first_0_1 q := by unfold n_d6_r2_first_0_1; positivity
  have hd:0<d_d6_r2_first_0_1 q := by unfold d_d6_r2_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_first_1_0 (q:ℝ):ℝ := 5633769522 + 7047288332*(q-10) + 3668826478*(q-10)^2 + 1068924324*(q-10)^3 + 194553939*(q-10)^4 + 23115146*(q-10)^5 + 1801496*(q-10)^6 + 89104*(q-10)^7 + 2544*(q-10)^8 + 32*(q-10)^9
private def d_d6_r2_first_1_0 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r2_first_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r2_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_first_1_0,n_d6_r2_first_1_0]
    ring
  have hn:0<n_d6_r2_first_1_0 q := by unfold n_d6_r2_first_1_0; positivity
  have hd:0<d_d6_r2_first_1_0 q := by unfold d_d6_r2_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_first_1_1 (q:ℝ):ℝ := 3587697851 + 3089225385*(q-10) + 1163312140*(q-10)^2 + 250237258*(q-10)^3 + 33631140*(q-10)^4 + 2891808*(q-10)^5 + 155360*(q-10)^6 + 4768*(q-10)^7 + 64*(q-10)^8
private def d_d6_r2_first_1_1 (q:ℝ):ℝ := q^3*(2*q - 1)^5
theorem d6_r2_first_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r2_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_first_1_1,n_d6_r2_first_1_1]
    ring
  have hn:0<n_d6_r2_first_1_1 q := by unfold n_d6_r2_first_1_1; positivity
  have hd:0<d_d6_r2_first_1_1 q := by unfold d_d6_r2_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_last_0_0 (q:ℝ):ℝ := 1357682351 + 1222553785*(q-10) + 479633285*(q-10)^2 + 107153573*(q-10)^3 + 14917090*(q-10)^4 + 1325528*(q-10)^5 + 73440*(q-10)^6 + 2320*(q-10)^7 + 32*(q-10)^8
private def d_d6_r2_last_0_0 (q:ℝ):ℝ := q^4*(2*q - 1)^5
theorem d6_r2_last_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r2c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_last_0_0 q*(upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r2c0 q 6))=n_d6_r2_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_last_0_0,n_d6_r2_last_0_0]
    ring
  have hn:0<n_d6_r2_last_0_0 q := by unfold n_d6_r2_last_0_0; positivity
  have hd:0<d_d6_r2_last_0_0 q := by unfold d_d6_r2_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_last_0_1 (q:ℝ):ℝ := 143304873922 + 137991222712*(q-10) + 59005290522*(q-10)^2 + 14706058519*(q-10)^3 + 2354391042*(q-10)^4 + 251097896*(q-10)^5 + 17840176*(q-10)^6 + 814256*(q-10)^7 + 21664*(q-10)^8 + 256*(q-10)^9
private def d_d6_r2_last_0_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r2_last_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r2c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_last_0_1 q*(upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r2c0 q 6))=n_d6_r2_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_last_0_1,n_d6_r2_last_0_1]
    ring
  have hn:0<n_d6_r2_last_0_1 q := by unfold n_d6_r2_last_0_1; positivity
  have hd:0<d_d6_r2_last_0_1 q := by unfold d_d6_r2_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_last_1_0 (q:ℝ):ℝ := 5633769522 + 4818799232*(q-10) + 1802629758*(q-10)^2 + 385294653*(q-10)^3 + 51471950*(q-10)^4 + 4401096*(q-10)^5 + 235216*(q-10)^6 + 7184*(q-10)^7 + 96*(q-10)^8
private def d_d6_r2_last_1_0 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r2_last_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r2c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_last_1_0 q*(upperV q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r2c0 q 6))=n_d6_r2_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_last_1_0,n_d6_r2_last_1_0]
    ring
  have hn:0<n_d6_r2_last_1_0 q := by unfold n_d6_r2_last_1_0; positivity
  have hd:0<d_d6_r2_last_1_0 q := by unfold d_d6_r2_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_last_1_1 (q:ℝ):ℝ := 3587697851 + 3089225385*(q-10) + 1163312140*(q-10)^2 + 250237258*(q-10)^3 + 33631140*(q-10)^4 + 2891808*(q-10)^5 + 155360*(q-10)^6 + 4768*(q-10)^7 + 64*(q-10)^8
private def d_d6_r2_last_1_1 (q:ℝ):ℝ := q^3*(2*q - 1)^5
theorem d6_r2_last_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r2c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_last_1_1 q*(upperS q (Phi q ((-5/2:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r2c0 q 6))=n_d6_r2_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_last_1_1,n_d6_r2_last_1_1]
    ring
  have hn:0<n_d6_r2_last_1_1 q := by unfold n_d6_r2_last_1_1; positivity
  have hd:0<d_d6_r2_last_1_1 q := by unfold d_d6_r2_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link0_0_0 (q:ℝ):ℝ := 5572713522 + 4793698432*(q-10) + 1798762878*(q-10)^2 + 385030077*(q-10)^3 + 51465166*(q-10)^4 + 4401096*(q-10)^5 + 235216*(q-10)^6 + 7184*(q-10)^7 + 96*(q-10)^8
private def d_d6_r2_link0_0_0 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r2_link0_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c0 q 6) - lowerV q (r2c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link0_0_0 q*(upperV q (r2c0 q 6) - lowerV q (r2c1 q 6))=n_d6_r2_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link0_0_0,n_d6_r2_link0_0_0]
    ring
  have hn:0<n_d6_r2_link0_0_0 q := by unfold n_d6_r2_link0_0_0; positivity
  have hd:0<d_d6_r2_link0_0_0 q := by unfold d_d6_r2_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link0_0_1 (q:ℝ):ℝ := 1473453722702 + 1557239743870*(q-10) + 740577317990*(q-10)^2 + 208704027973*(q-10)^3 + 38597026169*(q-10)^4 + 4894589018*(q-10)^5 + 431037080*(q-10)^6 + 26028960*(q-10)^7 + 1031504*(q-10)^8 + 24224*(q-10)^9 + 256*(q-10)^10
private def d_d6_r2_link0_0_1 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r2_link0_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c0 q 6) - lowerV q (r2c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link0_0_1 q*(upperS q (r2c0 q 6) - lowerV q (r2c1 q 6))=n_d6_r2_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link0_0_1,n_d6_r2_link0_0_1]
    ring
  have hn:0<n_d6_r2_link0_0_1 q := by unfold n_d6_r2_link0_0_1; positivity
  have hd:0<d_d6_r2_link0_0_1 q := by unfold d_d6_r2_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link0_1_0 (q:ℝ):ℝ := 288787682 + 207235358*(q-10) + 63419439*(q-10)^2 + 10743578*(q-10)^3 + 1089080*(q-10)^4 + 66096*(q-10)^5 + 2224*(q-10)^6 + 32*(q-10)^7
private def d_d6_r2_link0_1_0 (q:ℝ):ℝ := 2*q^4*(2*q - 1)^5
theorem d6_r2_link0_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c0 q 6) - lowerS q (r2c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link0_1_0 q*(upperV q (r2c0 q 6) - lowerS q (r2c1 q 6))=n_d6_r2_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link0_1_0,n_d6_r2_link0_1_0]
    ring
  have hn:0<n_d6_r2_link0_1_0 q := by unfold n_d6_r2_link0_1_0; positivity
  have hd:0<d_d6_r2_link0_1_0 q := by unfold d_d6_r2_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link0_1_1 (q:ℝ):ℝ := 147365676282 + 140980265168*(q-10) + 59948114944*(q-10)^2 + 14871259339*(q-10)^3 + 2371757042*(q-10)^4 + 252193096*(q-10)^5 + 17878544*(q-10)^6 + 814832*(q-10)^7 + 21664*(q-10)^8 + 256*(q-10)^9
private def d_d6_r2_link0_1_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r2_link0_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c0 q 6) - lowerS q (r2c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link0_1_1 q*(upperS q (r2c0 q 6) - lowerS q (r2c1 q 6))=n_d6_r2_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link0_1_1,n_d6_r2_link0_1_1]
    ring
  have hn:0<n_d6_r2_link0_1_1 q := by unfold n_d6_r2_link0_1_1; positivity
  have hd:0<d_d6_r2_link0_1_1 q := by unfold d_d6_r2_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link1_0_0 (q:ℝ):ℝ := 23577135963 + 20320435085*(q-10) + 7642423519*(q-10)^2 + 1639992197*(q-10)^3 + 219802906*(q-10)^4 + 18852120*(q-10)^5 + 1010880*(q-10)^6 + 30992*(q-10)^7 + 416*(q-10)^8
private def d_d6_r2_link1_0_0 (q:ℝ):ℝ := 13*q^5*(2*q - 1)^5
theorem d6_r2_link1_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c1 q 6) - lowerV q (r2c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link1_0_0 q*(upperV q (r2c1 q 6) - lowerV q (r2c2 q 6))=n_d6_r2_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link1_0_0,n_d6_r2_link1_0_0]
    ring
  have hn:0<n_d6_r2_link1_0_0 q := by unfold n_d6_r2_link1_0_0; positivity
  have hd:0<d_d6_r2_link1_0_0 q := by unfold d_d6_r2_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link1_0_1 (q:ℝ):ℝ := 2002553855786 + 1908637068216*(q-10) + 808246282934*(q-10)^2 + 199607007167*(q-10)^3 + 31683737090*(q-10)^4 + 3352200232*(q-10)^5 + 236406768*(q-10)^6 + 10715952*(q-10)^7 + 283296*(q-10)^8 + 3328*(q-10)^9
private def d_d6_r2_link1_0_1 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r2_link1_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c1 q 6) - lowerV q (r2c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link1_0_1 q*(upperS q (r2c1 q 6) - lowerV q (r2c2 q 6))=n_d6_r2_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link1_0_1,n_d6_r2_link1_0_1]
    ring
  have hn:0<n_d6_r2_link1_0_1 q := by unfold n_d6_r2_link1_0_1; positivity
  have hd:0<d_d6_r2_link1_0_1 q := by unfold d_d6_r2_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link1_1_0 (q:ℝ):ℝ := 2066932429786 + 1961834100416*(q-10) + 827476038154*(q-10)^2 + 203578777541*(q-10)^3 + 32196405350*(q-10)^4 + 3394547992*(q-10)^5 + 238592848*(q-10)^6 + 10780432*(q-10)^7 + 284128*(q-10)^8 + 3328*(q-10)^9
private def d_d6_r2_link1_1_0 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r2_link1_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c1 q 6) - lowerS q (r2c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link1_1_0 q*(upperV q (r2c1 q 6) - lowerS q (r2c2 q 6))=n_d6_r2_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link1_1_0,n_d6_r2_link1_1_0]
    ring
  have hn:0<n_d6_r2_link1_1_0 q := by unfold n_d6_r2_link1_1_0; positivity
  have hd:0<d_d6_r2_link1_1_0 q := by unfold d_d6_r2_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link1_1_1 (q:ℝ):ℝ := 99379443543 + 84791791353*(q-10) + 31649636540*(q-10)^2 + 6750681744*(q-10)^3 + 899955096*(q-10)^4 + 76787984*(q-10)^5 + 4095104*(q-10)^6 + 124800*(q-10)^7 + 1664*(q-10)^8
private def d_d6_r2_link1_1_1 (q:ℝ):ℝ := 13*q^4*(2*q - 1)^5
theorem d6_r2_link1_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c1 q 6) - lowerS q (r2c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link1_1_1 q*(upperS q (r2c1 q 6) - lowerS q (r2c2 q 6))=n_d6_r2_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link1_1_1,n_d6_r2_link1_1_1]
    ring
  have hn:0<n_d6_r2_link1_1_1 q := by unfold n_d6_r2_link1_1_1; positivity
  have hd:0<d_d6_r2_link1_1_1 q := by unfold d_d6_r2_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link2_0_0 (q:ℝ):ℝ := 16827118563 + 15477413605*(q-10) + 6151414145*(q-10)^2 + 1384570497*(q-10)^3 + 193499770*(q-10)^4 + 17223416*(q-10)^5 + 954720*(q-10)^6 + 30160*(q-10)^7 + 416*(q-10)^8
private def d_d6_r2_link2_0_0 (q:ℝ):ℝ := 13*q^5*(2*q - 1)^5
theorem d6_r2_link2_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c2 q 6) - lowerV q (r2c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link2_0_0 q*(upperV q (r2c2 q 6) - lowerV q (r2c3 q 6))=n_d6_r2_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link2_0_0,n_d6_r2_link2_0_0]
    ring
  have hn:0<n_d6_r2_link2_0_0 q := by unfold n_d6_r2_link2_0_0; positivity
  have hd:0<d_d6_r2_link2_0_0 q := by unfold d_d6_r2_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link2_0_1 (q:ℝ):ℝ := 5569421786 + 7784215416*(q-10) + 3869157394*(q-10)^2 + 1003356307*(q-10)^3 + 154777490*(q-10)^4 + 14832696*(q-10)^5 + 871728*(q-10)^6 + 28912*(q-10)^7 + 416*(q-10)^8
private def d_d6_r2_link2_0_1 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r2_link2_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c2 q 6) - lowerV q (r2c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link2_0_1 q*(upperS q (r2c2 q 6) - lowerV q (r2c3 q 6))=n_d6_r2_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link2_0_1,n_d6_r2_link2_0_1]
    ring
  have hn:0<n_d6_r2_link2_0_1 q := by unfold n_d6_r2_link2_0_1; positivity
  have hd:0<d_d6_r2_link2_0_1 q := by unfold d_d6_r2_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link2_1_0 (q:ℝ):ℝ := 1924050926986 + 1845419785056*(q-10) + 785963257766*(q-10)^2 + 195116827313*(q-10)^3 + 31118062206*(q-10)^4 + 3306586616*(q-10)^5 + 234108368*(q-10)^6 + 10649808*(q-10)^7 + 282464*(q-10)^8 + 3328*(q-10)^9
private def d_d6_r2_link2_1_0 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r2_link2_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c2 q 6) - lowerS q (r2c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link2_1_0 q*(upperV q (r2c2 q 6) - lowerS q (r2c3 q 6))=n_d6_r2_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link2_1_0,n_d6_r2_link2_1_0]
    ring
  have hn:0<n_d6_r2_link2_1_0 q := by unfold n_d6_r2_link2_1_0; positivity
  have hd:0<d_d6_r2_link2_1_0 q := by unfold d_d6_r2_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link2_1_1 (q:ℝ):ℝ := 46557796863 + 40126578965*(q-10) + 15118011068*(q-10)^2 + 3252746434*(q-10)^3 + 437196372*(q-10)^4 + 37593504*(q-10)^5 + 2019680*(q-10)^6 + 61984*(q-10)^7 + 832*(q-10)^8
private def d_d6_r2_link2_1_1 (q:ℝ):ℝ := 13*q^4*(2*q - 1)^5
theorem d6_r2_link2_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c2 q 6) - lowerS q (r2c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link2_1_1 q*(upperS q (r2c2 q 6) - lowerS q (r2c3 q 6))=n_d6_r2_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link2_1_1,n_d6_r2_link2_1_1]
    ring
  have hn:0<n_d6_r2_link2_1_1 q := by unfold n_d6_r2_link2_1_1; positivity
  have hd:0<d_d6_r2_link2_1_1 q := by unfold d_d6_r2_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link3_0_0 (q:ℝ):ℝ := 121450854986 + 104826444856*(q-10) + 39417900286*(q-10)^2 + 8443619735*(q-10)^3 + 1127908090*(q-10)^4 + 96279256*(q-10)^5 + 5131568*(q-10)^6 + 156208*(q-10)^7 + 2080*(q-10)^8
private def d_d6_r2_link3_0_0 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r2_link3_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c3 q 6) - lowerV q (r2c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link3_0_0 q*(upperV q (r2c3 q 6) - lowerV q (r2c4 q 6))=n_d6_r2_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link3_0_0,n_d6_r2_link3_0_0]
    ring
  have hn:0<n_d6_r2_link3_0_0 q := by unfold n_d6_r2_link3_0_0; positivity
  have hd:0<d_d6_r2_link3_0_0 q := by unfold d_d6_r2_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link3_0_1 (q:ℝ):ℝ := 8779661786 + 6509195586*(q-10) + 2060587641*(q-10)^2 + 361389110*(q-10)^3 + 37951944*(q-10)^4 + 2388048*(q-10)^5 + 83408*(q-10)^6 + 1248*(q-10)^7
private def d_d6_r2_link3_0_1 (q:ℝ):ℝ := 26*q^4*(2*q - 1)^5
theorem d6_r2_link3_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c3 q 6) - lowerV q (r2c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link3_0_1 q*(upperS q (r2c3 q 6) - lowerV q (r2c4 q 6))=n_d6_r2_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link3_0_1,n_d6_r2_link3_0_1]
    ring
  have hn:0<n_d6_r2_link3_0_1 q := by unfold n_d6_r2_link3_0_1; positivity
  have hd:0<d_d6_r2_link3_0_1 q := by unfold d_d6_r2_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link3_1_0 (q:ℝ):ℝ := 19847689714326 + 20882973931550*(q-10) + 9889033701142*(q-10)^2 + 2775538051343*(q-10)^3 + 511318654103*(q-10)^4 + 64604868102*(q-10)^5 + 5669764360*(q-10)^6 + 341270176*(q-10)^7 + 13483184*(q-10)^8 + 315744*(q-10)^9 + 3328*(q-10)^10
private def d_d6_r2_link3_1_0 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r2_link3_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c3 q 6) - lowerS q (r2c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link3_1_0 q*(upperV q (r2c3 q 6) - lowerS q (r2c4 q 6))=n_d6_r2_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link3_1_0,n_d6_r2_link3_1_0]
    ring
  have hn:0<n_d6_r2_link3_1_0 q := by unfold n_d6_r2_link3_1_0; positivity
  have hd:0<d_d6_r2_link3_1_0 q := by unfold d_d6_r2_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link3_1_1 (q:ℝ):ℝ := 1990183209506 + 1893570751248*(q-10) + 801027519360*(q-10)^2 + 197741586973*(q-10)^3 + 31393097614*(q-10)^4 + 3323915608*(q-10)^5 + 234716144*(q-10)^6 + 10658960*(q-10)^7 + 282464*(q-10)^8 + 3328*(q-10)^9
private def d_d6_r2_link3_1_1 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r2_link3_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c3 q 6) - lowerS q (r2c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link3_1_1 q*(upperS q (r2c3 q 6) - lowerS q (r2c4 q 6))=n_d6_r2_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link3_1_1,n_d6_r2_link3_1_1]
    ring
  have hn:0<n_d6_r2_link3_1_1 q := by unfold n_d6_r2_link3_1_1; positivity
  have hd:0<d_d6_r2_link3_1_1 q := by unfold d_d6_r2_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link4_0_0 (q:ℝ):ℝ := 17587438563 + 15866021605*(q-10) + 6230825345*(q-10)^2 + 1392680577*(q-10)^3 + 193913722*(q-10)^4 + 17231864*(q-10)^5 + 954720*(q-10)^6 + 30160*(q-10)^7 + 416*(q-10)^8
private def d_d6_r2_link4_0_0 (q:ℝ):ℝ := 13*q^4*(2*q - 1)^5
theorem d6_r2_link4_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c4 q 6) - lowerV q (r2c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link4_0_0 q*(upperV q (r2c4 q 6) - lowerV q (r2c5 q 6))=n_d6_r2_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link4_0_0,n_d6_r2_link4_0_0]
    ring
  have hn:0<n_d6_r2_link4_0_0 q := by unfold n_d6_r2_link4_0_0; positivity
  have hd:0<d_d6_r2_link4_0_0 q := by unfold d_d6_r2_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link4_0_1 (q:ℝ):ℝ := 8610701786 + 9338647416*(q-10) + 4186802194*(q-10)^2 + 1035796627*(q-10)^3 + 156433298*(q-10)^4 + 14866488*(q-10)^5 + 871728*(q-10)^6 + 28912*(q-10)^7 + 416*(q-10)^8
private def d_d6_r2_link4_0_1 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r2_link4_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c4 q 6) - lowerV q (r2c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link4_0_1 q*(upperS q (r2c4 q 6) - lowerV q (r2c5 q 6))=n_d6_r2_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link4_0_1,n_d6_r2_link4_0_1]
    ring
  have hn:0<n_d6_r2_link4_0_1 q := by unfold n_d6_r2_link4_0_1; positivity
  have hd:0<d_d6_r2_link4_0_1 q := by unfold d_d6_r2_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link4_1_0 (q:ℝ):ℝ := 1927092206986 + 1846974217056*(q-10) + 786280902566*(q-10)^2 + 195149267633*(q-10)^3 + 31119718014*(q-10)^4 + 3306620408*(q-10)^5 + 234108368*(q-10)^6 + 10649808*(q-10)^7 + 282464*(q-10)^8 + 3328*(q-10)^9
private def d_d6_r2_link4_1_0 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r2_link4_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c4 q 6) - lowerS q (r2c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link4_1_0 q*(upperV q (r2c4 q 6) - lowerS q (r2c5 q 6))=n_d6_r2_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link4_1_0,n_d6_r2_link4_1_0]
    ring
  have hn:0<n_d6_r2_link4_1_0 q := by unfold n_d6_r2_link4_1_0; positivity
  have hd:0<d_d6_r2_link4_1_0 q := by unfold d_d6_r2_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link4_1_1 (q:ℝ):ℝ := 46633828863 + 40157836565*(q-10) + 15122826428*(q-10)^2 + 3253075906*(q-10)^3 + 437204820*(q-10)^4 + 37593504*(q-10)^5 + 2019680*(q-10)^6 + 61984*(q-10)^7 + 832*(q-10)^8
private def d_d6_r2_link4_1_1 (q:ℝ):ℝ := 13*q^3*(2*q - 1)^5
theorem d6_r2_link4_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c4 q 6) - lowerS q (r2c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link4_1_1 q*(upperS q (r2c4 q 6) - lowerS q (r2c5 q 6))=n_d6_r2_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link4_1_1,n_d6_r2_link4_1_1]
    ring
  have hn:0<n_d6_r2_link4_1_1 q := by unfold n_d6_r2_link4_1_1; positivity
  have hd:0<d_d6_r2_link4_1_1 q := by unfold d_d6_r2_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link5_0_0 (q:ℝ):ℝ := 124492134986 + 106380876856*(q-10) + 39735545086*(q-10)^2 + 8476060055*(q-10)^3 + 1129563898*(q-10)^4 + 96313048*(q-10)^5 + 5131568*(q-10)^6 + 156208*(q-10)^7 + 2080*(q-10)^8
private def d_d6_r2_link5_0_0 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r2_link5_0_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c5 q 6) - lowerV q (r2c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link5_0_0 q*(upperV q (r2c5 q 6) - lowerV q (r2c6 q 6))=n_d6_r2_link5_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link5_0_0,n_d6_r2_link5_0_0]
    ring
  have hn:0<n_d6_r2_link5_0_0 q := by unfold n_d6_r2_link5_0_0; positivity
  have hd:0<d_d6_r2_link5_0_0 q := by unfold d_d6_r2_link5_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link5_0_1 (q:ℝ):ℝ := 8931725786 + 6571710786*(q-10) + 2070218361*(q-10)^2 + 362048054*(q-10)^3 + 37968840*(q-10)^4 + 2388048*(q-10)^5 + 83408*(q-10)^6 + 1248*(q-10)^7
private def d_d6_r2_link5_0_1 (q:ℝ):ℝ := 26*q^3*(2*q - 1)^5
theorem d6_r2_link5_0_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c5 q 6) - lowerV q (r2c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link5_0_1 q*(upperS q (r2c5 q 6) - lowerV q (r2c6 q 6))=n_d6_r2_link5_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link5_0_1,n_d6_r2_link5_0_1]
    ring
  have hn:0<n_d6_r2_link5_0_1 q := by unfold n_d6_r2_link5_0_1; positivity
  have hd:0<d_d6_r2_link5_0_1 q := by unfold d_d6_r2_link5_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link5_1_0 (q:ℝ):ℝ := 19271323828326 + 20341376499750*(q-10) + 9663086516762*(q-10)^2 + 2720594803077*(q-10)^3 + 502734525197*(q-10)^4 + 63711103794*(q-10)^5 + 5607741880*(q-10)^6 + 338503776*(q-10)^7 + 13411216*(q-10)^8 + 314912*(q-10)^9 + 3328*(q-10)^10
private def d_d6_r2_link5_1_0 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r2_link5_1_0 {q:ℝ} (hq:10≤q) : 0 < upperV q (r2c5 q 6) - lowerS q (r2c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link5_1_0 q*(upperV q (r2c5 q 6) - lowerS q (r2c6 q 6))=n_d6_r2_link5_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link5_1_0,n_d6_r2_link5_1_0]
    ring
  have hn:0<n_d6_r2_link5_1_0 q := by unfold n_d6_r2_link5_1_0; positivity
  have hd:0<d_d6_r2_link5_1_0 q := by unfold d_d6_r2_link5_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r2_link5_1_1 (q:ℝ):ℝ := 1932546620906 + 1845174666928*(q-10) + 783272409354*(q-10)^2 + 194022773147*(q-10)^3 + 30906566106*(q-10)^4 + 3283192328*(q-10)^5 + 232586224*(q-10)^6 + 10595312*(q-10)^7 + 281632*(q-10)^8 + 3328*(q-10)^9
private def d_d6_r2_link5_1_1 (q:ℝ):ℝ := 52*q^3*(2*q - 1)^5
theorem d6_r2_link5_1_1 {q:ℝ} (hq:10≤q) : 0 < upperS q (r2c5 q 6) - lowerS q (r2c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-10 := by linarith
  have he:d_d6_r2_link5_1_1 q*(upperS q (r2c5 q 6) - lowerS q (r2c6 q 6))=n_d6_r2_link5_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r2c0,r2c1,r2c2,r2c3,r2c4,r2c5,r2c6,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r2_link5_1_1,n_d6_r2_link5_1_1]
    ring
  have hn:0<n_d6_r2_link5_1_1 q := by unfold n_d6_r2_link5_1_1; positivity
  have hd:0<d_d6_r2_link5_1_1 q := by unfold d_d6_r2_link5_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d6_r2_start_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_start_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_finish_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_finish_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link4_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link5_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link5_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link5_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r2_link5_1_1
