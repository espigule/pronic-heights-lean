import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d5_r1_start_0 (q:ℝ):ℝ := 189170038527 + 96247231728*(q-17) + 21374598168*(q-17)^2 + 2706909528*(q-17)^3 + 213856947*(q-17)^4 + 10794968*(q-17)^5 + 340040*(q-17)^6 + 6112*(q-17)^7 + 48*(q-17)^8
private def d_d5_r1_start_0 (q:ℝ):ℝ := 6339155701824 + 3424528297476*(q-17) + 822177140400*(q-17)^2 + 115139599608*(q-17)^3 + 10365170704*(q-17)^4 + 622035204*(q-17)^5 + 24885152*(q-17)^6 + 639968*(q-17)^7 + 9600*(q-17)^8 + 64*(q-17)^9
theorem d5_r1_start_0 {q:ℝ} (hq:17≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)))=n_d5_r1_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_start_0,n_d5_r1_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_start_0 q := by unfold n_d5_r1_start_0; positivity
  have hd:0<d_d5_r1_start_0 q := by unfold d_d5_r1_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_start_1 (q:ℝ):ℝ := 66061742367 + 33389152818*(q-17) + 7368413010*(q-17)^2 + 927518046*(q-17)^3 + 72851473*(q-17)^4 + 3656632*(q-17)^5 + 114552*(q-17)^6 + 2048*(q-17)^7 + 16*(q-17)^8
private def d_d5_r1_start_1 (q:ℝ):ℝ := 372891511872 + 179508046212*(q-17) + 37804064364*(q-17)^2 + 4549149132*(q-17)^3 + 342118916*(q-17)^4 + 16465664*(q-17)^5 + 495264*(q-17)^6 + 8512*(q-17)^7 + 64*(q-17)^8
theorem d5_r1_start_1 {q:ℝ} (hq:17≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)))=n_d5_r1_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_start_1,n_d5_r1_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_start_1 q := by unfold n_d5_r1_start_1; positivity
  have hd:0<d_d5_r1_start_1 q := by unfold d_d5_r1_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_finish_0 (q:ℝ):ℝ := 7174053140717 + 3527998025006*(q-17) + 758913176538*(q-17)^2 + 93270470266*(q-17)^3 + 7163185035*(q-17)^4 + 352030952*(q-17)^5 + 10811112*(q-17)^6 + 189696*(q-17)^7 + 1456*(q-17)^8
private def d_d5_r1_finish_0 (q:ℝ):ℝ := 4847589654336 + 2333604600756*(q-17) + 491452836732*(q-17)^2 + 59138938716*(q-17)^3 + 4447545908*(q-17)^4 + 214053632*(q-17)^5 + 6438432*(q-17)^6 + 110656*(q-17)^7 + 832*(q-17)^8
theorem d5_r1_finish_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_finish_0 q*(upperV q (r1c5 q 5))=n_d5_r1_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_finish_0,n_d5_r1_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_finish_0 q := by unfold n_d5_r1_finish_0; positivity
  have hd:0<d_d5_r1_finish_0 q := by unfold d_d5_r1_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_finish_1 (q:ℝ):ℝ := 389718170701 + 166939292084*(q-17) + 30641605151*(q-17)^2 + 3124058086*(q-17)^3 + 191077224*(q-17)^4 + 7011056*(q-17)^5 + 142896*(q-17)^6 + 1248*(q-17)^7
private def d_d5_r1_finish_1 (q:ℝ):ℝ := 285152332608 + 120497192244*(q-17) + 21820920264*(q-17)^2 + 2195177556*(q-17)^3 + 132492256*(q-17)^4 + 4797728*(q-17)^5 + 96512*(q-17)^6 + 832*(q-17)^7
theorem d5_r1_finish_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_finish_1 q*(upperS q (r1c5 q 5))=n_d5_r1_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_finish_1,n_d5_r1_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_finish_1 q := by unfold n_d5_r1_finish_1; positivity
  have hd:0<d_d5_r1_finish_1 q := by unfold d_d5_r1_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_first_0_0 (q:ℝ):ℝ := 4208618208 + 1853036478*(q-17) + 349170462*(q-17)^2 + 36508353*(q-17)^3 + 2287896*(q-17)^4 + 85944*(q-17)^5 + 1792*(q-17)^6 + 16*(q-17)^7
private def d_d5_r1_first_0_0 (q:ℝ):ℝ := 99049307841 + 47317672908*(q-17) + 9889163262*(q-17)^2 + 1180983540*(q-17)^3 + 88144321*(q-17)^4 + 4210280*(q-17)^5 + 125688*(q-17)^6 + 2144*(q-17)^7 + 16*(q-17)^8
theorem d5_r1_first_0_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r1_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_first_0_0,n_d5_r1_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_first_0_0 q := by unfold n_d5_r1_first_0_0; positivity
  have hd:0<d_d5_r1_first_0_0 q := by unfold d_d5_r1_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_first_0_1 (q:ℝ):ℝ := 622886354751 + 301734307188*(q-17) + 63934994124*(q-17)^2 + 7739914608*(q-17)^3 + 585512407*(q-17)^4 + 28342520*(q-17)^5 + 857320*(q-17)^6 + 14816*(q-17)^7 + 112*(q-17)^8
private def d_d5_r1_first_0_1 (q:ℝ):ℝ := 396197231364 + 189270691632*(q-17) + 39556653048*(q-17)^2 + 4723934160*(q-17)^3 + 352577284*(q-17)^4 + 16841120*(q-17)^5 + 502752*(q-17)^6 + 8576*(q-17)^7 + 64*(q-17)^8
theorem d5_r1_first_0_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r1_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_first_0_1,n_d5_r1_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_first_0_1 q := by unfold n_d5_r1_first_0_1; positivity
  have hd:0<d_d5_r1_first_0_1 q := by unfold d_d5_r1_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_first_1_0 (q:ℝ):ℝ := 53267151873 + 28084545792*(q-17) + 6426659592*(q-17)^2 + 834723612*(q-17)^3 + 67371505*(q-17)^4 + 3462696*(q-17)^5 + 110744*(q-17)^6 + 2016*(q-17)^7 + 16*(q-17)^8
private def d_d5_r1_first_1_0 (q:ℝ):ℝ := 396197231364 + 189270691632*(q-17) + 39556653048*(q-17)^2 + 4723934160*(q-17)^3 + 352577284*(q-17)^4 + 16841120*(q-17)^5 + 502752*(q-17)^6 + 8576*(q-17)^7 + 64*(q-17)^8
theorem d5_r1_first_1_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r1_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_first_1_0,n_d5_r1_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_first_1_0 q := by unfold n_d5_r1_first_1_0; positivity
  have hd:0<d_d5_r1_first_1_0 q := by unfold d_d5_r1_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_first_1_1 (q:ℝ):ℝ := 9695868144 + 4170929919*(q-17) + 768841944*(q-17)^2 + 78724074*(q-17)^3 + 4835824*(q-17)^4 + 178208*(q-17)^5 + 3648*(q-17)^6 + 32*(q-17)^7
private def d_d5_r1_first_1_1 (q:ℝ):ℝ := 5826429873 + 2440661355*(q-17) + 438147171*(q-17)^2 + 43696257*(q-17)^3 + 2614592*(q-17)^4 + 93864*(q-17)^5 + 1872*(q-17)^6 + 16*(q-17)^7
theorem d5_r1_first_1_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r1_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_first_1_1,n_d5_r1_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_first_1_1 q := by unfold n_d5_r1_first_1_1; positivity
  have hd:0<d_d5_r1_first_1_1 q := by unfold d_d5_r1_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_last_0_0 (q:ℝ):ℝ := 4208618208 + 1853036478*(q-17) + 349170462*(q-17)^2 + 36508353*(q-17)^3 + 2287896*(q-17)^4 + 85944*(q-17)^5 + 1792*(q-17)^6 + 16*(q-17)^7
private def d_d5_r1_last_0_0 (q:ℝ):ℝ := 99049307841 + 47317672908*(q-17) + 9889163262*(q-17)^2 + 1180983540*(q-17)^3 + 88144321*(q-17)^4 + 4210280*(q-17)^5 + 125688*(q-17)^6 + 2144*(q-17)^7 + 16*(q-17)^8
theorem d5_r1_last_0_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r1c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_last_0_0 q*(upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r1c0 q 5))=n_d5_r1_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_last_0_0,n_d5_r1_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_last_0_0 q := by unfold n_d5_r1_last_0_0; positivity
  have hd:0<d_d5_r1_last_0_0 q := by unfold d_d5_r1_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_last_0_1 (q:ℝ):ℝ := 666755944383 + 325756035468*(q-17) + 69609312477*(q-17)^2 + 8497267314*(q-17)^3 + 648110784*(q-17)^4 + 31628560*(q-17)^5 + 964432*(q-17)^6 + 16800*(q-17)^7 + 128*(q-17)^8
private def d_d5_r1_last_0_1 (q:ℝ):ℝ := 396197231364 + 189270691632*(q-17) + 39556653048*(q-17)^2 + 4723934160*(q-17)^3 + 352577284*(q-17)^4 + 16841120*(q-17)^5 + 502752*(q-17)^6 + 8576*(q-17)^7 + 64*(q-17)^8
theorem d5_r1_last_0_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r1c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_last_0_1 q*(upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r1c0 q 5))=n_d5_r1_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_last_0_1,n_d5_r1_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_last_0_1 q := by unfold n_d5_r1_last_0_1; positivity
  have hd:0<d_d5_r1_last_0_1 q := by unfold d_d5_r1_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_last_1_0 (q:ℝ):ℝ := 9397562241 + 4062817512*(q-17) + 752341239*(q-17)^2 + 77370906*(q-17)^3 + 4773128*(q-17)^4 + 176656*(q-17)^5 + 3632*(q-17)^6 + 32*(q-17)^7
private def d_d5_r1_last_1_0 (q:ℝ):ℝ := 396197231364 + 189270691632*(q-17) + 39556653048*(q-17)^2 + 4723934160*(q-17)^3 + 352577284*(q-17)^4 + 16841120*(q-17)^5 + 502752*(q-17)^6 + 8576*(q-17)^7 + 64*(q-17)^8
theorem d5_r1_last_1_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r1c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_last_1_0 q*(upperV q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r1c0 q 5))=n_d5_r1_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_last_1_0,n_d5_r1_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_last_1_0 q := by unfold n_d5_r1_last_1_0; positivity
  have hd:0<d_d5_r1_last_1_0 q := by unfold d_d5_r1_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_last_1_1 (q:ℝ):ℝ := 9695868144 + 4170929919*(q-17) + 768841944*(q-17)^2 + 78724074*(q-17)^3 + 4835824*(q-17)^4 + 178208*(q-17)^5 + 3648*(q-17)^6 + 32*(q-17)^7
private def d_d5_r1_last_1_1 (q:ℝ):ℝ := 5826429873 + 2440661355*(q-17) + 438147171*(q-17)^2 + 43696257*(q-17)^3 + 2614592*(q-17)^4 + 93864*(q-17)^5 + 1872*(q-17)^6 + 16*(q-17)^7
theorem d5_r1_last_1_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r1c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_last_1_1 q*(upperS q (Phi q ((-9/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r1c0 q 5))=n_d5_r1_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_last_1_1,n_d5_r1_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_last_1_1 q := by unfold n_d5_r1_last_1_1; positivity
  have hd:0<d_d5_r1_last_1_1 q := by unfold d_d5_r1_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link0_0_0 (q:ℝ):ℝ := 14639777169 + 6322363689*(q-17) + 1166804145*(q-17)^2 + 119380035*(q-17)^3 + 7317984*(q-17)^4 + 268920*(q-17)^5 + 5488*(q-17)^6 + 48*(q-17)^7
private def d_d5_r1_link0_0_0 (q:ℝ):ℝ := 6735352933188 + 3613798989108*(q-17) + 861733793448*(q-17)^2 + 119863533768*(q-17)^3 + 10717747988*(q-17)^4 + 638876324*(q-17)^5 + 25387904*(q-17)^6 + 648544*(q-17)^7 + 9664*(q-17)^8 + 64*(q-17)^9
theorem d5_r1_link0_0_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c0 q 5) - lowerV q (r1c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link0_0_0 q*(upperV q (r1c0 q 5) - lowerV q (r1c1 q 5))=n_d5_r1_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link0_0_0,n_d5_r1_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link0_0_0 q := by unfold n_d5_r1_link0_0_0; positivity
  have hd:0<d_d5_r1_link0_0_0 q := by unfold d_d5_r1_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link0_0_1 (q:ℝ):ℝ := 5718098152704 + 3123799001952*(q-17) + 758464739379*(q-17)^2 + 107426068065*(q-17)^3 + 9781488601*(q-17)^4 + 593767556*(q-17)^5 + 24029512*(q-17)^6 + 625168*(q-17)^7 + 9488*(q-17)^8 + 64*(q-17)^9
private def d_d5_r1_link0_0_1 (q:ℝ):ℝ := 3367676466594 + 1806899494554*(q-17) + 430866896724*(q-17)^2 + 59931766884*(q-17)^3 + 5358873994*(q-17)^4 + 319438162*(q-17)^5 + 12693952*(q-17)^6 + 324272*(q-17)^7 + 4832*(q-17)^8 + 32*(q-17)^9
theorem d5_r1_link0_0_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c0 q 5) - lowerV q (r1c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link0_0_1 q*(upperS q (r1c0 q 5) - lowerV q (r1c1 q 5))=n_d5_r1_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link0_0_1,n_d5_r1_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link0_0_1 q := by unfold n_d5_r1_link0_0_1; positivity
  have hd:0<d_d5_r1_link0_0_1 q := by unfold d_d5_r1_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link0_1_0 (q:ℝ):ℝ := 373134273 + 133647660*(q-17) + 19847097*(q-17)^2 + 1565832*(q-17)^3 + 69288*(q-17)^4 + 1632*(q-17)^5 + 16*(q-17)^6
private def d_d5_r1_link0_1_0 (q:ℝ):ℝ := 198098615682 + 94635345816*(q-17) + 19778326524*(q-17)^2 + 2361967080*(q-17)^3 + 176288642*(q-17)^4 + 8420560*(q-17)^5 + 251376*(q-17)^6 + 4288*(q-17)^7 + 32*(q-17)^8
theorem d5_r1_link0_1_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c0 q 5) - lowerS q (r1c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link0_1_0 q*(upperV q (r1c0 q 5) - lowerS q (r1c1 q 5))=n_d5_r1_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link0_1_0,n_d5_r1_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link0_1_0 q := by unfold n_d5_r1_link0_1_0; positivity
  have hd:0<d_d5_r1_link0_1_0 q := by unfold d_d5_r1_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link0_1_1 (q:ℝ):ℝ := 672602534913 + 327880199664*(q-17) + 69930857151*(q-17)^2 + 8523225378*(q-17)^3 + 649289488*(q-17)^4 + 31657104*(q-17)^5 + 964720*(q-17)^6 + 16800*(q-17)^7 + 128*(q-17)^8
private def d_d5_r1_link0_1_1 (q:ℝ):ℝ := 396197231364 + 189270691632*(q-17) + 39556653048*(q-17)^2 + 4723934160*(q-17)^3 + 352577284*(q-17)^4 + 16841120*(q-17)^5 + 502752*(q-17)^6 + 8576*(q-17)^7 + 64*(q-17)^8
theorem d5_r1_link0_1_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c0 q 5) - lowerS q (r1c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link0_1_1 q*(upperS q (r1c0 q 5) - lowerS q (r1c1 q 5))=n_d5_r1_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link0_1_1,n_d5_r1_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link0_1_1 q := by unfold n_d5_r1_link0_1_1; positivity
  have hd:0<d_d5_r1_link0_1_1 q := by unfold d_d5_r1_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link1_0_0 (q:ℝ):ℝ := 60313217954 + 26343349106*(q-17) + 4910638016*(q-17)^2 + 506804941*(q-17)^3 + 31294800*(q-17)^4 + 1156800*(q-17)^5 + 23712*(q-17)^6 + 208*(q-17)^7
private def d_d5_r1_link1_0_0 (q:ℝ):ℝ := 21889897032861 + 11744846714601*(q-17) + 2800634828706*(q-17)^2 + 389556484746*(q-17)^3 + 34832680961*(q-17)^4 + 2076348053*(q-17)^5 + 82510688*(q-17)^6 + 2107768*(q-17)^7 + 31408*(q-17)^8 + 208*(q-17)^9
theorem d5_r1_link1_0_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c1 q 5) - lowerV q (r1c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link1_0_0 q*(upperV q (r1c1 q 5) - lowerV q (r1c2 q 5))=n_d5_r1_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link1_0_0,n_d5_r1_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link1_0_0 q := by unfold n_d5_r1_link1_0_0; positivity
  have hd:0<d_d5_r1_link1_0_0 q := by unfold d_d5_r1_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link1_0_1 (q:ℝ):ℝ := 8904096251435 + 4334216854835*(q-17) + 922772440439*(q-17)^2 + 112239643657*(q-17)^3 + 8531017992*(q-17)^4 + 414927688*(q-17)^5 + 12611664*(q-17)^6 + 219024*(q-17)^7 + 1664*(q-17)^8
private def d_d5_r1_link1_0_1 (q:ℝ):ℝ := 87559588131444 + 46979386858404*(q-17) + 11202539314824*(q-17)^2 + 1558225938984*(q-17)^3 + 139330723844*(q-17)^4 + 8305392212*(q-17)^5 + 330042752*(q-17)^6 + 8431072*(q-17)^7 + 125632*(q-17)^8 + 832*(q-17)^9
theorem d5_r1_link1_0_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c1 q 5) - lowerV q (r1c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link1_0_1 q*(upperS q (r1c1 q 5) - lowerV q (r1c2 q 5))=n_d5_r1_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link1_0_1,n_d5_r1_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link1_0_1 q := by unfold n_d5_r1_link1_0_1; positivity
  have hd:0<d_d5_r1_link1_0_1 q := by unfold d_d5_r1_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link1_1_0 (q:ℝ):ℝ := 9055583428133 + 4397674050065*(q-17) + 934164266885*(q-17)^2 + 113375746339*(q-17)^3 + 8598997384*(q-17)^4 + 417368152*(q-17)^5 + 12660336*(q-17)^6 + 219440*(q-17)^7 + 1664*(q-17)^8
private def d_d5_r1_link1_1_0 (q:ℝ):ℝ := 87559588131444 + 46979386858404*(q-17) + 11202539314824*(q-17)^2 + 1558225938984*(q-17)^3 + 139330723844*(q-17)^4 + 8305392212*(q-17)^5 + 330042752*(q-17)^6 + 8431072*(q-17)^7 + 125632*(q-17)^8 + 832*(q-17)^9
theorem d5_r1_link1_1_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c1 q 5) - lowerS q (r1c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link1_1_0 q*(upperV q (r1c1 q 5) - lowerS q (r1c2 q 5))=n_d5_r1_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link1_1_0,n_d5_r1_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link1_1_0 q := by unfold n_d5_r1_link1_1_0; positivity
  have hd:0<d_d5_r1_link1_1_0 q := by unfold d_d5_r1_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link1_1_1 (q:ℝ):ℝ := 260565100114 + 111533192765*(q-17) + 20458255650*(q-17)^2 + 2084634524*(q-17)^3 + 127445560*(q-17)^4 + 4674800*(q-17)^5 + 95264*(q-17)^6 + 832*(q-17)^7
private def d_d5_r1_link1_1_1 (q:ℝ):ℝ := 1287641001933 + 615129747804*(q-17) + 128559122406*(q-17)^2 + 15352786020*(q-17)^3 + 1145876173*(q-17)^4 + 54733640*(q-17)^5 + 1633944*(q-17)^6 + 27872*(q-17)^7 + 208*(q-17)^8
theorem d5_r1_link1_1_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c1 q 5) - lowerS q (r1c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link1_1_1 q*(upperS q (r1c1 q 5) - lowerS q (r1c2 q 5))=n_d5_r1_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link1_1_1,n_d5_r1_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link1_1_1 q := by unfold n_d5_r1_link1_1_1; positivity
  have hd:0<d_d5_r1_link1_1_1 q := by unfold d_d5_r1_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link2_0_0 (q:ℝ):ℝ := 48877200688 + 22367575222*(q-17) + 4336130470*(q-17)^2 + 462642413*(q-17)^3 + 29390408*(q-17)^4 + 1113128*(q-17)^5 + 23296*(q-17)^6 + 208*(q-17)^7
private def d_d5_r1_link2_0_0 (q:ℝ):ℝ := 21889897032861 + 11744846714601*(q-17) + 2800634828706*(q-17)^2 + 389556484746*(q-17)^3 + 34832680961*(q-17)^4 + 2076348053*(q-17)^5 + 82510688*(q-17)^6 + 2107768*(q-17)^7 + 31408*(q-17)^8 + 208*(q-17)^9
theorem d5_r1_link2_0_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c2 q 5) - lowerV q (r1c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link2_0_0 q*(upperV q (r1c2 q 5) - lowerV q (r1c3 q 5))=n_d5_r1_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link2_0_0,n_d5_r1_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link2_0_0 q := by unfold n_d5_r1_link2_0_0; positivity
  have hd:0<d_d5_r1_link2_0_0 q := by unfold d_d5_r1_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link2_0_1 (q:ℝ):ℝ := 18629871523 + 12596134519*(q-17) + 3031497583*(q-17)^2 + 370648781*(q-17)^3 + 25785376*(q-17)^4 + 1038920*(q-17)^5 + 22672*(q-17)^6 + 208*(q-17)^7
private def d_d5_r1_link2_0_1 (q:ℝ):ℝ := 87559588131444 + 46979386858404*(q-17) + 11202539314824*(q-17)^2 + 1558225938984*(q-17)^3 + 139330723844*(q-17)^4 + 8305392212*(q-17)^5 + 330042752*(q-17)^6 + 8431072*(q-17)^7 + 125632*(q-17)^8 + 832*(q-17)^9
theorem d5_r1_link2_0_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c2 q 5) - lowerV q (r1c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link2_0_1 q*(upperS q (r1c2 q 5) - lowerV q (r1c3 q 5))=n_d5_r1_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link2_0_1,n_d5_r1_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link2_0_1 q := by unfold n_d5_r1_link2_0_1; positivity
  have hd:0<d_d5_r1_link2_0_1 q := by unfold d_d5_r1_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link2_1_0 (q:ℝ):ℝ := 8724687026461 + 4261273762285*(q-17) + 910045316437*(q-17)^2 + 111003918671*(q-17)^3 + 8458887560*(q-17)^4 + 412395736*(q-17)^5 + 12562160*(q-17)^6 + 218608*(q-17)^7 + 1664*(q-17)^8
private def d_d5_r1_link2_1_0 (q:ℝ):ℝ := 87559588131444 + 46979386858404*(q-17) + 11202539314824*(q-17)^2 + 1558225938984*(q-17)^3 + 139330723844*(q-17)^4 + 8305392212*(q-17)^5 + 330042752*(q-17)^6 + 8431072*(q-17)^7 + 125632*(q-17)^8 + 832*(q-17)^9
theorem d5_r1_link2_1_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c2 q 5) - lowerS q (r1c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link2_1_0 q*(upperV q (r1c2 q 5) - lowerS q (r1c3 q 5))=n_d5_r1_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link2_1_0,n_d5_r1_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link2_1_0 q := by unfold n_d5_r1_link2_1_0; positivity
  have hd:0<d_d5_r1_link2_1_0 q := by unfold d_d5_r1_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link2_1_1 (q:ℝ):ℝ := 125703060224 + 54140990515*(q-17) + 9987769560*(q-17)^2 + 1023131170*(q-17)^3 + 62861568*(q-17)^4 + 2316704*(q-17)^5 + 47424*(q-17)^6 + 416*(q-17)^7
private def d_d5_r1_link2_1_1 (q:ℝ):ℝ := 1287641001933 + 615129747804*(q-17) + 128559122406*(q-17)^2 + 15352786020*(q-17)^3 + 1145876173*(q-17)^4 + 54733640*(q-17)^5 + 1633944*(q-17)^6 + 27872*(q-17)^7 + 208*(q-17)^8
theorem d5_r1_link2_1_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c2 q 5) - lowerS q (r1c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link2_1_1 q*(upperS q (r1c2 q 5) - lowerS q (r1c3 q 5))=n_d5_r1_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link2_1_1,n_d5_r1_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link2_1_1 q := by unfold n_d5_r1_link2_1_1; positivity
  have hd:0<d_d5_r1_link2_1_1 q := by unfold d_d5_r1_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link3_0_0 (q:ℝ):ℝ := 303782204131 + 133093326763*(q-17) + 24852417847*(q-17)^2 + 2565826337*(q-17)^3 + 158277632*(q-17)^4 + 5836648*(q-17)^5 + 119184*(q-17)^6 + 1040*(q-17)^7
private def d_d5_r1_link3_0_0 (q:ℝ):ℝ := 87559588131444 + 46979386858404*(q-17) + 11202539314824*(q-17)^2 + 1558225938984*(q-17)^3 + 139330723844*(q-17)^4 + 8305392212*(q-17)^5 + 330042752*(q-17)^6 + 8431072*(q-17)^7 + 125632*(q-17)^8 + 832*(q-17)^9
theorem d5_r1_link3_0_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c3 q 5) - lowerV q (r1c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link3_0_0 q*(upperV q (r1c3 q 5) - lowerV q (r1c4 q 5))=n_d5_r1_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link3_0_0,n_d5_r1_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link3_0_0 q := by unfold n_d5_r1_link3_0_0; positivity
  have hd:0<d_d5_r1_link3_0_0 q := by unfold d_d5_r1_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link3_0_1 (q:ℝ):ℝ := 12119282515 + 4484640812*(q-17) + 687971535*(q-17)^2 + 56033528*(q-17)^3 + 2556664*(q-17)^4 + 61984*(q-17)^5 + 624*(q-17)^6
private def d_d5_r1_link3_0_1 (q:ℝ):ℝ := 2575282003866 + 1230259495608*(q-17) + 257118244812*(q-17)^2 + 30705572040*(q-17)^3 + 2291752346*(q-17)^4 + 109467280*(q-17)^5 + 3267888*(q-17)^6 + 55744*(q-17)^7 + 416*(q-17)^8
theorem d5_r1_link3_0_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c3 q 5) - lowerV q (r1c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link3_0_1 q*(upperS q (r1c3 q 5) - lowerV q (r1c4 q 5))=n_d5_r1_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link3_0_1,n_d5_r1_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link3_0_1 q := by unfold n_d5_r1_link3_0_1; positivity
  have hd:0<d_d5_r1_link3_0_1 q := by unfold d_d5_r1_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link3_1_0 (q:ℝ):ℝ := 74467752123968 + 40666566922394*(q-17) + 9870579507131*(q-17)^2 + 1397613879127*(q-17)^3 + 127224913429*(q-17)^4 + 7721368804*(q-17)^5 + 312431912*(q-17)^6 + 8127600*(q-17)^7 + 123344*(q-17)^8 + 832*(q-17)^9
private def d_d5_r1_link3_1_0 (q:ℝ):ℝ := 43779794065722 + 23489693429202*(q-17) + 5601269657412*(q-17)^2 + 779112969492*(q-17)^3 + 69665361922*(q-17)^4 + 4152696106*(q-17)^5 + 165021376*(q-17)^6 + 4215536*(q-17)^7 + 62816*(q-17)^8 + 416*(q-17)^9
theorem d5_r1_link3_1_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c3 q 5) - lowerS q (r1c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link3_1_0 q*(upperV q (r1c3 q 5) - lowerS q (r1c4 q 5))=n_d5_r1_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link3_1_0,n_d5_r1_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link3_1_0 q := by unfold n_d5_r1_link3_1_0; positivity
  have hd:0<d_d5_r1_link3_1_0 q := by unfold d_d5_r1_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link3_1_1 (q:ℝ):ℝ := 8767281038195 + 4271145637204*(q-17) + 910442427825*(q-17)^2 + 110911799242*(q-17)^3 + 8445808448*(q-17)^4 + 411665488*(q-17)^5 + 12542608*(q-17)^6 + 218400*(q-17)^7 + 1664*(q-17)^8
private def d_d5_r1_link3_1_1 (q:ℝ):ℝ := 5150564007732 + 2460518991216*(q-17) + 514236489624*(q-17)^2 + 61411144080*(q-17)^3 + 4583504692*(q-17)^4 + 218934560*(q-17)^5 + 6535776*(q-17)^6 + 111488*(q-17)^7 + 832*(q-17)^8
theorem d5_r1_link3_1_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c3 q 5) - lowerS q (r1c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link3_1_1 q*(upperS q (r1c3 q 5) - lowerS q (r1c4 q 5))=n_d5_r1_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link3_1_1,n_d5_r1_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link3_1_1 q := by unfold n_d5_r1_link3_1_1; positivity
  have hd:0<d_d5_r1_link3_1_1 q := by unfold d_d5_r1_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link4_0_0 (q:ℝ):ℝ := 112069060211 + 49316901508*(q-17) + 9272363745*(q-17)^2 + 966220642*(q-17)^3 + 60300824*(q-17)^4 + 2254928*(q-17)^5 + 46800*(q-17)^6 + 416*(q-17)^7
private def d_d5_r1_link4_0_0 (q:ℝ):ℝ := 5150564007732 + 2460518991216*(q-17) + 514236489624*(q-17)^2 + 61411144080*(q-17)^3 + 4583504692*(q-17)^4 + 218934560*(q-17)^5 + 6535776*(q-17)^6 + 111488*(q-17)^7 + 832*(q-17)^8
theorem d5_r1_link4_0_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c4 q 5) - lowerV q (r1c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link4_0_0 q*(upperV q (r1c4 q 5) - lowerV q (r1c5 q 5))=n_d5_r1_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link4_0_0,n_d5_r1_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link4_0_0 q := by unfold n_d5_r1_link4_0_0; positivity
  have hd:0<d_d5_r1_link4_0_0 q := by unfold d_d5_r1_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link4_0_1 (q:ℝ):ℝ := 190535651 + 64292997*(q-17) + 8411280*(q-17)^2 + 537400*(q-17)^3 + 16848*(q-17)^4 + 208*(q-17)^5
private def d_d5_r1_link4_0_1 (q:ℝ):ℝ := 151487176698 + 63457195230*(q-17) + 11391826446*(q-17)^2 + 1136102682*(q-17)^3 + 67979392*(q-17)^4 + 2440464*(q-17)^5 + 48672*(q-17)^6 + 416*(q-17)^7
theorem d5_r1_link4_0_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c4 q 5) - lowerV q (r1c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link4_0_1 q*(upperS q (r1c4 q 5) - lowerV q (r1c5 q 5))=n_d5_r1_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link4_0_1,n_d5_r1_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link4_0_1 q := by unfold n_d5_r1_link4_0_1; positivity
  have hd:0<d_d5_r1_link4_0_1 q := by unfold d_d5_r1_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link4_1_0 (q:ℝ):ℝ := 147531893690432 + 80665956269344*(q-17) + 19602715750977*(q-17)^2 + 2778843417880*(q-17)^3 + 253239963573*(q-17)^4 + 15385642480*(q-17)^5 + 623181832*(q-17)^6 + 16226912*(q-17)^7 + 246480*(q-17)^8 + 1664*(q-17)^9
private def d_d5_r1_link4_1_0 (q:ℝ):ℝ := 5150564007732 + 2460518991216*(q-17) + 514236489624*(q-17)^2 + 61411144080*(q-17)^3 + 4583504692*(q-17)^4 + 218934560*(q-17)^5 + 6535776*(q-17)^6 + 111488*(q-17)^7 + 832*(q-17)^8
theorem d5_r1_link4_1_0 {q:ℝ} (hq:17≤q) : 0 < upperV q (r1c4 q 5) - lowerS q (r1c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link4_1_0 q*(upperV q (r1c4 q 5) - lowerS q (r1c5 q 5))=n_d5_r1_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link4_1_0,n_d5_r1_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link4_1_0 q := by unfold n_d5_r1_link4_1_0; positivity
  have hd:0<d_d5_r1_link4_1_0 q := by unfold d_d5_r1_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r1_link4_1_1 (q:ℝ):ℝ := 8672135461315 + 4232180643513*(q-17) + 903628077249*(q-17)^2 + 110252012597*(q-17)^3 + 8407605752*(q-17)^4 + 410342504*(q-17)^5 + 12517232*(q-17)^6 + 218192*(q-17)^7 + 1664*(q-17)^8
private def d_d5_r1_link4_1_1 (q:ℝ):ℝ := 302974353396 + 126914390460*(q-17) + 22783652892*(q-17)^2 + 2272205364*(q-17)^3 + 135958784*(q-17)^4 + 4880928*(q-17)^5 + 97344*(q-17)^6 + 832*(q-17)^7
theorem d5_r1_link4_1_1 {q:ℝ} (hq:17≤q) : 0 < upperS q (r1c4 q 5) - lowerS q (r1c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-17 := by linarith
  have he:d_d5_r1_link4_1_1 q*(upperS q (r1c4 q 5) - lowerS q (r1c5 q 5))=n_d5_r1_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r1c0,r1c1,r1c2,r1c3,r1c4,r1c5,d_d5_r1_link4_1_1,n_d5_r1_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r1_link4_1_1 q := by unfold n_d5_r1_link4_1_1; positivity
  have hd:0<d_d5_r1_link4_1_1 q := by unfold d_d5_r1_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d5_r1_start_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_start_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_finish_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_finish_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r1_link4_1_1
