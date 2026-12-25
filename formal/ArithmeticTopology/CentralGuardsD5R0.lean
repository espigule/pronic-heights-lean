import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d5_r0_start_0 (q:ℝ):ℝ := 111793891394 + 60815313188*(q-16) + 14434035178*(q-16)^2 + 1952841852*(q-16)^3 + 164772147*(q-16)^4 + 8880392*(q-16)^5 + 298600*(q-16)^6 + 5728*(q-16)^7 + 48*(q-16)^8
private def d_d5_r0_start_0 (q:ℝ):ℝ := 3631432335360 + 2087097401344*(q-16) + 533089118208*(q-16)^2 + 79423432448*(q-16)^3 + 7606537020*(q-16)^4 + 485634084*(q-16)^5 + 20668800*(q-16)^6 + 565472*(q-16)^7 + 9024*(q-16)^8 + 64*(q-16)^9
theorem d5_r0_start_0 {q:ℝ} (hq:16≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 5)))=n_d5_r0_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_start_0,n_d5_r0_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_start_0 q := by unfold n_d5_r0_start_0; positivity
  have hd:0<d_d5_r0_start_0 q := by unfold d_d5_r0_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_start_1 (q:ℝ):ℝ := 39182791874 + 21161085100*(q-16) + 4988077110*(q-16)^2 + 670458218*(q-16)^3 + 56216033*(q-16)^4 + 3011432*(q-16)^5 + 100664*(q-16)^6 + 1920*(q-16)^7 + 16*(q-16)^8
private def d_d5_r0_start_1 (q:ℝ):ℝ := 226964520960 + 116258305024*(q-16) + 26051925824*(q-16)^2 + 3335719164*(q-16)^3 + 266926116*(q-16)^4 + 13669248*(q-16)^5 + 437472*(q-16)^6 + 8000*(q-16)^7 + 64*(q-16)^8
theorem d5_r0_start_1 {q:ℝ} (hq:16≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 5)))=n_d5_r0_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_start_1,n_d5_r0_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_start_1 q := by unfold n_d5_r0_start_1; positivity
  have hd:0<d_d5_r0_start_1 q := by unfold d_d5_r0_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_finish_0 (q:ℝ):ℝ := 4318519598938 + 2263026946900*(q-16) + 518718790262*(q-16)^2 + 67928375230*(q-16)^3 + 5558659515*(q-16)^4 + 291066360*(q-16)^5 + 9524008*(q-16)^6 + 178048*(q-16)^7 + 1456*(q-16)^8
private def d_d5_r0_finish_0 (q:ℝ):ℝ := 2950538772480 + 1511357965312*(q-16) + 338675035712*(q-16)^2 + 43364349132*(q-16)^3 + 3470039508*(q-16)^4 + 177700224*(q-16)^5 + 5687136*(q-16)^6 + 104000*(q-16)^7 + 832*(q-16)^8
theorem d5_r0_finish_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_finish_0 q*(upperV q (r0c5 q 5))=n_d5_r0_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_finish_0,n_d5_r0_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_finish_0 q := by unfold n_d5_r0_finish_0; positivity
  have hd:0<d_d5_r0_finish_0 q := by unfold d_d5_r0_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_finish_1 (q:ℝ):ℝ := 250480633498 + 114298153784*(q-16) + 22347900909*(q-16)^2 + 2427045510*(q-16)^3 + 158121704*(q-16)^4 + 6179888*(q-16)^5 + 134160*(q-16)^6 + 1248*(q-16)^7
private def d_d5_r0_finish_1 (q:ℝ):ℝ := 184408673280 + 82934330752*(q-16) + 15983794060*(q-16)^2 + 1711284692*(q-16)^3 + 109922176*(q-16)^4 + 4236128*(q-16)^5 + 90688*(q-16)^6 + 832*(q-16)^7
theorem d5_r0_finish_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_finish_1 q*(upperS q (r0c5 q 5))=n_d5_r0_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_finish_1,n_d5_r0_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_finish_1 q := by unfold n_d5_r0_finish_1; positivity
  have hd:0<d_d5_r0_finish_1 q := by unfold d_d5_r0_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_first_0_0 (q:ℝ):ℝ := 2670447567 + 1255488109*(q-16) + 252539883*(q-16)^2 + 28180929*(q-16)^3 + 1884496*(q-16)^4 + 75528*(q-16)^5 + 1680*(q-16)^6 + 16*(q-16)^7
private def d_d5_r0_first_0_0 (q:ℝ):ℝ := 60523872256 + 30750031872*(q-16) + 6834816512*(q-16)^2 + 868069440*(q-16)^3 + 68904321*(q-16)^4 + 3500280*(q-16)^5 + 111128*(q-16)^6 + 2016*(q-16)^7 + 16*(q-16)^8
theorem d5_r0_first_0_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r0_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_first_0_0,n_d5_r0_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_first_0_0 q := by unfold n_d5_r0_first_0_0; positivity
  have hd:0<d_d5_r0_first_0_0 q := by unfold d_d5_r0_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_first_0_1 (q:ℝ):ℝ := 377905139582 + 194878684632*(q-16) + 43957451342*(q-16)^2 + 5664656068*(q-16)^3 + 456148887*(q-16)^4 + 23503464*(q-16)^5 + 756744*(q-16)^6 + 13920*(q-16)^7 + 112*(q-16)^8
private def d_d5_r0_first_0_1 (q:ℝ):ℝ := 242095489024 + 123000127488*(q-16) + 27339266048*(q-16)^2 + 3472277760*(q-16)^3 + 275617284*(q-16)^4 + 14001120*(q-16)^5 + 444512*(q-16)^6 + 8064*(q-16)^7 + 64*(q-16)^8
theorem d5_r0_first_0_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerV q (Phi q 1 [] (etaPhi q 5)))=n_d5_r0_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_first_0_1,n_d5_r0_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_first_0_1 q := by unfold n_d5_r0_first_0_1; positivity
  have hd:0<d_d5_r0_first_0_1 q := by unfold d_d5_r0_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_first_1_0 (q:ℝ):ℝ := 30838559614 + 17482574424*(q-16) + 4293710098*(q-16)^2 + 597719336*(q-16)^3 + 51649745*(q-16)^4 + 2839672*(q-16)^5 + 97080*(q-16)^6 + 1888*(q-16)^7 + 16*(q-16)^8
private def d_d5_r0_first_1_0 (q:ℝ):ℝ := 242095489024 + 123000127488*(q-16) + 27339266048*(q-16)^2 + 3472277760*(q-16)^3 + 275617284*(q-16)^4 + 14001120*(q-16)^5 + 444512*(q-16)^6 + 8064*(q-16)^7 + 64*(q-16)^8
theorem d5_r0_first_1_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r0_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_first_1_0,n_d5_r0_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_first_1_0 q := by unfold n_d5_r0_first_1_0; positivity
  have hd:0<d_d5_r0_first_1_0 q := by unfold d_d5_r0_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_first_1_1 (q:ℝ):ℝ := 6219717327 + 2850944333*(q-16) + 559956634*(q-16)^2 + 61091018*(q-16)^3 + 3998384*(q-16)^4 + 156992*(q-16)^5 + 3424*(q-16)^6 + 32*(q-16)^7
private def d_d5_r0_first_1_1 (q:ℝ):ℝ := 3782742016 + 1685455616*(q-16) + 321835056*(q-16)^2 + 34139649*(q-16)^3 + 2172792*(q-16)^4 + 82968*(q-16)^5 + 1760*(q-16)^6 + 16*(q-16)^7
theorem d5_r0_first_1_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 5)) - lowerS q (Phi q 1 [] (etaPhi q 5)))=n_d5_r0_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_first_1_1,n_d5_r0_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_first_1_1 q := by unfold n_d5_r0_first_1_1; positivity
  have hd:0<d_d5_r0_first_1_1 q := by unfold d_d5_r0_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_last_0_0 (q:ℝ):ℝ := 2670447567 + 1255488109*(q-16) + 252539883*(q-16)^2 + 28180929*(q-16)^3 + 1884496*(q-16)^4 + 75528*(q-16)^5 + 1680*(q-16)^6 + 16*(q-16)^7
private def d_d5_r0_last_0_0 (q:ℝ):ℝ := 60523872256 + 30750031872*(q-16) + 6834816512*(q-16)^2 + 868069440*(q-16)^3 + 68904321*(q-16)^4 + 3500280*(q-16)^5 + 111128*(q-16)^6 + 2016*(q-16)^7 + 16*(q-16)^8
theorem d5_r0_last_0_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r0c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_last_0_0 q*(upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r0c0 q 5))=n_d5_r0_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_last_0_0,n_d5_r0_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_last_0_0 q := by unfold n_d5_r0_last_0_0; positivity
  have hd:0<d_d5_r0_last_0_0 q := by unfold d_d5_r0_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_last_0_1 (q:ℝ):ℝ := 406275704702 + 211184133080*(q-16) + 48011387558*(q-16)^2 + 6235311291*(q-16)^3 + 505969312*(q-16)^4 + 26269064*(q-16)^5 + 852160*(q-16)^6 + 15792*(q-16)^7 + 128*(q-16)^8
private def d_d5_r0_last_0_1 (q:ℝ):ℝ := 242095489024 + 123000127488*(q-16) + 27339266048*(q-16)^2 + 3472277760*(q-16)^3 + 275617284*(q-16)^4 + 14001120*(q-16)^5 + 444512*(q-16)^6 + 8064*(q-16)^7 + 64*(q-16)^8
theorem d5_r0_last_0_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r0c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_last_0_1 q*(upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerV q (r0c0 q 5))=n_d5_r0_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_last_0_1,n_d5_r0_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_last_0_1 q := by unfold n_d5_r0_last_0_1; positivity
  have hd:0<d_d5_r0_last_0_1 q := by unfold d_d5_r0_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_last_1_0 (q:ℝ):ℝ := 2467994494 + 1177125976*(q-16) + 239773882*(q-16)^2 + 27064113*(q-16)^3 + 1829320*(q-16)^4 + 74072*(q-16)^5 + 1664*(q-16)^6 + 16*(q-16)^7
private def d_d5_r0_last_1_0 (q:ℝ):ℝ := 242095489024 + 123000127488*(q-16) + 27339266048*(q-16)^2 + 3472277760*(q-16)^3 + 275617284*(q-16)^4 + 14001120*(q-16)^5 + 444512*(q-16)^6 + 8064*(q-16)^7 + 64*(q-16)^8
theorem d5_r0_last_1_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r0c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_last_1_0 q*(upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r0c0 q 5))=n_d5_r0_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_last_1_0,n_d5_r0_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_last_1_0 q := by unfold n_d5_r0_last_1_0; positivity
  have hd:0<d_d5_r0_last_1_0 q := by unfold d_d5_r0_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_last_1_1 (q:ℝ):ℝ := 6219717327 + 2850944333*(q-16) + 559956634*(q-16)^2 + 61091018*(q-16)^3 + 3998384*(q-16)^4 + 156992*(q-16)^5 + 3424*(q-16)^6 + 32*(q-16)^7
private def d_d5_r0_last_1_1 (q:ℝ):ℝ := 3782742016 + 1685455616*(q-16) + 321835056*(q-16)^2 + 34139649*(q-16)^3 + 2172792*(q-16)^4 + 82968*(q-16)^5 + 1760*(q-16)^6 + 16*(q-16)^7
theorem d5_r0_last_1_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r0c0 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_last_1_1 q*(upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 5)) - lowerS q (r0c0 q 5))=n_d5_r0_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_last_1_1,n_d5_r0_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_last_1_1 q := by unfold n_d5_r0_last_1_1; positivity
  have hd:0<d_d5_r0_last_1_1 q := by unfold d_d5_r0_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link0_0_0 (q:ℝ):ℝ := 16464533374 + 7508717528*(q-16) + 1464725366*(q-16)^2 + 158507861*(q-16)^3 + 10281800*(q-16)^4 + 399928*(q-16)^5 + 8640*(q-16)^6 + 80*(q-16)^7
private def d_d5_r0_link0_0_0 (q:ℝ):ℝ := 3873527824384 + 2210097528832*(q-16) + 560428384256*(q-16)^2 + 82895710208*(q-16)^3 + 7882154304*(q-16)^4 + 499635204*(q-16)^5 + 21113312*(q-16)^6 + 573536*(q-16)^7 + 9088*(q-16)^8 + 64*(q-16)^9
theorem d5_r0_link0_0_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c0 q 5) - lowerV q (r0c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link0_0_0 q*(upperV q (r0c0 q 5) - lowerV q (r0c1 q 5))=n_d5_r0_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link0_0_0,n_d5_r0_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link0_0_0 q := by unfold n_d5_r0_link0_0_0; positivity
  have hd:0<d_d5_r0_link0_0_0 q := by unfold d_d5_r0_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link0_0_1 (q:ℝ):ℝ := 6572931685278 + 3817955827290*(q-16) + 985698480250*(q-16)^2 + 148456856251*(q-16)^3 + 14374696739*(q-16)^4 + 927971736*(q-16)^5 + 39940104*(q-16)^6 + 1105168*(q-16)^7 + 17840*(q-16)^8 + 128*(q-16)^9
private def d_d5_r0_link0_0_1 (q:ℝ):ℝ := 3873527824384 + 2210097528832*(q-16) + 560428384256*(q-16)^2 + 82895710208*(q-16)^3 + 7882154304*(q-16)^4 + 499635204*(q-16)^5 + 21113312*(q-16)^6 + 573536*(q-16)^7 + 9088*(q-16)^8 + 64*(q-16)^9
theorem d5_r0_link0_0_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c0 q 5) - lowerV q (r0c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link0_0_1 q*(upperS q (r0c0 q 5) - lowerV q (r0c1 q 5))=n_d5_r0_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link0_0_1,n_d5_r0_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link0_0_1 q := by unfold n_d5_r0_link0_0_1; positivity
  have hd:0<d_d5_r0_link0_0_1 q := by unfold d_d5_r0_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link0_1_0 (q:ℝ):ℝ := 701125630 + 270037616*(q-16) + 43243347*(q-16)^2 + 3687464*(q-16)^3 + 176680*(q-16)^4 + 4512*(q-16)^5 + 48*(q-16)^6
private def d_d5_r0_link0_1_0 (q:ℝ):ℝ := 121047744512 + 61500063744*(q-16) + 13669633024*(q-16)^2 + 1736138880*(q-16)^3 + 137808642*(q-16)^4 + 7000560*(q-16)^5 + 222256*(q-16)^6 + 4032*(q-16)^7 + 32*(q-16)^8
theorem d5_r0_link0_1_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c0 q 5) - lowerS q (r0c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link0_1_0 q*(upperV q (r0c0 q 5) - lowerS q (r0c1 q 5))=n_d5_r0_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link0_1_0,n_d5_r0_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link0_1_0 q := by unfold n_d5_r0_link0_1_0; positivity
  have hd:0<d_d5_r0_link0_1_0 q := by unfold d_d5_r0_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link0_1_1 (q:ℝ):ℝ := 411181448254 + 213081819780*(q-16) + 48317237340*(q-16)^2 + 6261599787*(q-16)^3 + 507240240*(q-16)^4 + 26301832*(q-16)^5 + 852512*(q-16)^6 + 15792*(q-16)^7 + 128*(q-16)^8
private def d_d5_r0_link0_1_1 (q:ℝ):ℝ := 242095489024 + 123000127488*(q-16) + 27339266048*(q-16)^2 + 3472277760*(q-16)^3 + 275617284*(q-16)^4 + 14001120*(q-16)^5 + 444512*(q-16)^6 + 8064*(q-16)^7 + 64*(q-16)^8
theorem d5_r0_link0_1_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c0 q 5) - lowerS q (r0c1 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link0_1_1 q*(upperS q (r0c0 q 5) - lowerS q (r0c1 q 5))=n_d5_r0_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link0_1_1,n_d5_r0_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link0_1_1 q := by unfold n_d5_r0_link0_1_1; positivity
  have hd:0<d_d5_r0_link0_1_1 q := by unfold d_d5_r0_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link1_0_0 (q:ℝ):ℝ := 2623261647 + 1243495021*(q-16) + 251397099*(q-16)^2 + 28132545*(q-16)^3 + 1883728*(q-16)^4 + 75528*(q-16)^5 + 1680*(q-16)^6 + 16*(q-16)^7
private def d_d5_r0_link1_0_0 (q:ℝ):ℝ := 968381956096 + 552524382208*(q-16) + 140107096064*(q-16)^2 + 20723927552*(q-16)^3 + 1970538576*(q-16)^4 + 124908801*(q-16)^5 + 5278328*(q-16)^6 + 143384*(q-16)^7 + 2272*(q-16)^8 + 16*(q-16)^9
theorem d5_r0_link1_0_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c1 q 5) - lowerV q (r0c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link1_0_0 q*(upperV q (r0c1 q 5) - lowerV q (r0c2 q 5))=n_d5_r0_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link1_0_0,n_d5_r0_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link1_0_0 q := by unfold n_d5_r0_link1_0_0; positivity
  have hd:0<d_d5_r0_link1_0_0 q := by unfold d_d5_r0_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link1_0_1 (q:ℝ):ℝ := 406086961022 + 211136160728*(q-16) + 48006816422*(q-16)^2 + 6235117755*(q-16)^3 + 505966240*(q-16)^4 + 26269064*(q-16)^5 + 852160*(q-16)^6 + 15792*(q-16)^7 + 128*(q-16)^8
private def d_d5_r0_link1_0_1 (q:ℝ):ℝ := 3873527824384 + 2210097528832*(q-16) + 560428384256*(q-16)^2 + 82895710208*(q-16)^3 + 7882154304*(q-16)^4 + 499635204*(q-16)^5 + 21113312*(q-16)^6 + 573536*(q-16)^7 + 9088*(q-16)^8 + 64*(q-16)^9
theorem d5_r0_link1_0_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c1 q 5) - lowerV q (r0c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link1_0_1 q*(upperS q (r0c1 q 5) - lowerV q (r0c2 q 5))=n_d5_r0_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link1_0_1,n_d5_r0_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link1_0_1 q := by unfold n_d5_r0_link1_0_1; positivity
  have hd:0<d_d5_r0_link1_0_1 q := by unfold d_d5_r0_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link1_1_0 (q:ℝ):ℝ := 2279250814 + 1129153624*(q-16) + 235202746*(q-16)^2 + 26870577*(q-16)^3 + 1826248*(q-16)^4 + 74072*(q-16)^5 + 1664*(q-16)^6 + 16*(q-16)^7
private def d_d5_r0_link1_1_0 (q:ℝ):ℝ := 3873527824384 + 2210097528832*(q-16) + 560428384256*(q-16)^2 + 82895710208*(q-16)^3 + 7882154304*(q-16)^4 + 499635204*(q-16)^5 + 21113312*(q-16)^6 + 573536*(q-16)^7 + 9088*(q-16)^8 + 64*(q-16)^9
theorem d5_r0_link1_1_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c1 q 5) - lowerS q (r0c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link1_1_0 q*(upperV q (r0c1 q 5) - lowerS q (r0c2 q 5))=n_d5_r0_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link1_1_0,n_d5_r0_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link1_1_0 q := by unfold n_d5_r0_link1_1_0; positivity
  have hd:0<d_d5_r0_link1_1_0 q := by unfold d_d5_r0_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link1_1_1 (q:ℝ):ℝ := 6216768207 + 2850379085*(q-16) + 559920538*(q-16)^2 + 61090250*(q-16)^3 + 3998384*(q-16)^4 + 156992*(q-16)^5 + 3424*(q-16)^6 + 32*(q-16)^7
private def d_d5_r0_link1_1_1 (q:ℝ):ℝ := 60523872256 + 30750031872*(q-16) + 6834816512*(q-16)^2 + 868069440*(q-16)^3 + 68904321*(q-16)^4 + 3500280*(q-16)^5 + 111128*(q-16)^6 + 2016*(q-16)^7 + 16*(q-16)^8
theorem d5_r0_link1_1_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c1 q 5) - lowerS q (r0c2 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link1_1_1 q*(upperS q (r0c1 q 5) - lowerS q (r0c2 q 5))=n_d5_r0_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link1_1_1,n_d5_r0_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link1_1_1 q := by unfold n_d5_r0_link1_1_1; positivity
  have hd:0<d_d5_r0_link1_1_1 q := by unfold d_d5_r0_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link2_0_0 (q:ℝ):ℝ := 38403863427 + 17922951881*(q-16) + 3566775305*(q-16)^2 + 392726781*(q-16)^3 + 25859200*(q-16)^4 + 1018896*(q-16)^5 + 22256*(q-16)^6 + 208*(q-16)^7
private def d_d5_r0_link2_0_0 (q:ℝ):ℝ := 12588965429248 + 7182816968704*(q-16) + 1821392248832*(q-16)^2 + 269411058176*(q-16)^3 + 25617001488*(q-16)^4 + 1623814413*(q-16)^5 + 68618264*(q-16)^6 + 1863992*(q-16)^7 + 29536*(q-16)^8 + 208*(q-16)^9
theorem d5_r0_link2_0_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c2 q 5) - lowerV q (r0c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link2_0_0 q*(upperV q (r0c2 q 5) - lowerV q (r0c3 q 5))=n_d5_r0_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link2_0_0,n_d5_r0_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link2_0_0 q := by unfold n_d5_r0_link2_0_0; positivity
  have hd:0<d_d5_r0_link2_0_0 q := by unfold d_d5_r0_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link2_0_1 (q:ℝ):ℝ := 5480745014630 + 2834734486648*(q-16) + 641266859618*(q-16)^2 + 82875830291*(q-16)^3 + 6692966240*(q-16)^4 + 345882088*(q-16)^5 + 11170432*(q-16)^6 + 206128*(q-16)^7 + 1664*(q-16)^8
private def d_d5_r0_link2_0_1 (q:ℝ):ℝ := 50355861716992 + 28731267874816*(q-16) + 7285568995328*(q-16)^2 + 1077644232704*(q-16)^3 + 102468005952*(q-16)^4 + 6495257652*(q-16)^5 + 274473056*(q-16)^6 + 7455968*(q-16)^7 + 118144*(q-16)^8 + 832*(q-16)^9
theorem d5_r0_link2_0_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c2 q 5) - lowerV q (r0c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link2_0_1 q*(upperS q (r0c2 q 5) - lowerV q (r0c3 q 5))=n_d5_r0_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link2_0_1,n_d5_r0_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link2_0_1 q := by unfold n_d5_r0_link2_0_1; positivity
  have hd:0<d_d5_r0_link2_0_1 q := by unfold d_d5_r0_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link2_1_0 (q:ℝ):ℝ := 5394687633766 + 2795622001912*(q-16) + 633650777014*(q-16)^2 + 82052176473*(q-16)^3 + 6639536656*(q-16)^4 + 343803128*(q-16)^5 + 11125504*(q-16)^6 + 205712*(q-16)^7 + 1664*(q-16)^8
private def d_d5_r0_link2_1_0 (q:ℝ):ℝ := 50355861716992 + 28731267874816*(q-16) + 7285568995328*(q-16)^2 + 1077644232704*(q-16)^3 + 102468005952*(q-16)^4 + 6495257652*(q-16)^5 + 274473056*(q-16)^6 + 7455968*(q-16)^7 + 118144*(q-16)^8 + 832*(q-16)^9
theorem d5_r0_link2_1_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c2 q 5) - lowerS q (r0c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link2_1_0 q*(upperV q (r0c2 q 5) - lowerS q (r0c3 q 5))=n_d5_r0_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link2_1_0,n_d5_r0_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link2_1_0 q := by unfold n_d5_r0_link2_1_0; positivity
  have hd:0<d_d5_r0_link2_1_0 q := by unfold d_d5_r0_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link2_1_1 (q:ℝ):ℝ := 167528393667 + 76383611037*(q-16) + 14923688926*(q-16)^2 + 1619724124*(q-16)^3 + 105471400*(q-16)^4 + 4120688*(q-16)^5 + 89440*(q-16)^6 + 832*(q-16)^7
private def d_d5_r0_link2_1_1 (q:ℝ):ℝ := 786810339328 + 399750414336*(q-16) + 88852614656*(q-16)^2 + 11284902720*(q-16)^3 + 895756173*(q-16)^4 + 45503640*(q-16)^5 + 1444664*(q-16)^6 + 26208*(q-16)^7 + 208*(q-16)^8
theorem d5_r0_link2_1_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c2 q 5) - lowerS q (r0c3 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link2_1_1 q*(upperS q (r0c2 q 5) - lowerS q (r0c3 q 5))=n_d5_r0_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link2_1_1,n_d5_r0_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link2_1_1 q := by unfold n_d5_r0_link2_1_1; positivity
  have hd:0<d_d5_r0_link2_1_1 q := by unfold d_d5_r0_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link3_0_0 (q:ℝ):ℝ := 100923691366 + 49014169592*(q-16) + 10056107038*(q-16)^2 + 1133092663*(q-16)^3 + 75884664*(q-16)^4 + 3025320*(q-16)^5 + 66560*(q-16)^6 + 624*(q-16)^7
private def d_d5_r0_link3_0_0 (q:ℝ):ℝ := 50355861716992 + 28731267874816*(q-16) + 7285568995328*(q-16)^2 + 1077644232704*(q-16)^3 + 102468005952*(q-16)^4 + 6495257652*(q-16)^5 + 274473056*(q-16)^6 + 7455968*(q-16)^7 + 118144*(q-16)^8 + 832*(q-16)^9
theorem d5_r0_link3_0_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c3 q 5) - lowerV q (r0c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link3_0_0 q*(upperV q (r0c3 q 5) - lowerV q (r0c4 q 5))=n_d5_r0_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link3_0_0,n_d5_r0_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link3_0_0 q := by unfold n_d5_r0_link3_0_0; positivity
  have hd:0<d_d5_r0_link3_0_0 q := by unfold d_d5_r0_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link3_0_1 (q:ℝ):ℝ := 2506303974 + 1035353200*(q-16) + 174577181*(q-16)^2 + 15438040*(q-16)^3 + 757048*(q-16)^4 + 19552*(q-16)^5 + 208*(q-16)^6
private def d_d5_r0_link3_0_1 (q:ℝ):ℝ := 1573620678656 + 799500828672*(q-16) + 177705229312*(q-16)^2 + 22569805440*(q-16)^3 + 1791512346*(q-16)^4 + 91007280*(q-16)^5 + 2889328*(q-16)^6 + 52416*(q-16)^7 + 416*(q-16)^8
theorem d5_r0_link3_0_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c3 q 5) - lowerV q (r0c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link3_0_1 q*(upperS q (r0c3 q 5) - lowerV q (r0c4 q 5))=n_d5_r0_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link3_0_1,n_d5_r0_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link3_0_1 q := by unfold n_d5_r0_link3_0_1; positivity
  have hd:0<d_d5_r0_link3_0_1 q := by unfold d_d5_r0_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link3_1_0 (q:ℝ):ℝ := 83958078572294 + 48872969459858*(q-16) + 12644125114130*(q-16)^2 + 1908217078041*(q-16)^3 + 185134751709*(q-16)^4 + 11974765880*(q-16)^5 + 516377784*(q-16)^6 + 14315184*(q-16)^7 + 231504*(q-16)^8 + 1664*(q-16)^9
private def d_d5_r0_link3_1_0 (q:ℝ):ℝ := 50355861716992 + 28731267874816*(q-16) + 7285568995328*(q-16)^2 + 1077644232704*(q-16)^3 + 102468005952*(q-16)^4 + 6495257652*(q-16)^5 + 274473056*(q-16)^6 + 7455968*(q-16)^7 + 118144*(q-16)^8 + 832*(q-16)^9
theorem d5_r0_link3_1_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c3 q 5) - lowerS q (r0c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link3_1_0 q*(upperV q (r0c3 q 5) - lowerS q (r0c4 q 5))=n_d5_r0_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link3_1_0,n_d5_r0_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link3_1_0 q := by unfold n_d5_r0_link3_1_0; positivity
  have hd:0<d_d5_r0_link3_1_0 q := by unfold d_d5_r0_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link3_1_1 (q:ℝ):ℝ := 5246084788006 + 2726000900788*(q-16) + 619732830156*(q-16)^2 + 80512145429*(q-16)^3 + 6537613952*(q-16)^4 + 339766648*(q-16)^5 + 11036896*(q-16)^6 + 204880*(q-16)^7 + 1664*(q-16)^8
private def d_d5_r0_link3_1_1 (q:ℝ):ℝ := 3147241357312 + 1599001657344*(q-16) + 355410458624*(q-16)^2 + 45139610880*(q-16)^3 + 3583024692*(q-16)^4 + 182014560*(q-16)^5 + 5778656*(q-16)^6 + 104832*(q-16)^7 + 832*(q-16)^8
theorem d5_r0_link3_1_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c3 q 5) - lowerS q (r0c4 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link3_1_1 q*(upperS q (r0c3 q 5) - lowerS q (r0c4 q 5))=n_d5_r0_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link3_1_1,n_d5_r0_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link3_1_1 q := by unfold n_d5_r0_link3_1_1; positivity
  have hd:0<d_d5_r0_link3_1_1 q := by unfold d_d5_r0_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link4_0_0 (q:ℝ):ℝ := 117218562406 + 54174212088*(q-16) + 10709599262*(q-16)^2 + 1174466359*(q-16)^3 + 77194168*(q-16)^4 + 3041896*(q-16)^5 + 66560*(q-16)^6 + 624*(q-16)^7
private def d_d5_r0_link4_0_0 (q:ℝ):ℝ := 3147241357312 + 1599001657344*(q-16) + 355410458624*(q-16)^2 + 45139610880*(q-16)^3 + 3583024692*(q-16)^4 + 182014560*(q-16)^5 + 5778656*(q-16)^6 + 104832*(q-16)^7 + 832*(q-16)^8
theorem d5_r0_link4_0_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c4 q 5) - lowerV q (r0c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link4_0_0 q*(upperV q (r0c4 q 5) - lowerV q (r0c5 q 5))=n_d5_r0_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link4_0_0,n_d5_r0_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link4_0_0 q := by unfold n_d5_r0_link4_0_0; positivity
  have hd:0<d_d5_r0_link4_0_0 q := by unfold d_d5_r0_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link4_0_1 (q:ℝ):ℝ := 3015518694 + 1164778608*(q-16) + 186909725*(q-16)^2 + 15960184*(q-16)^3 + 765336*(q-16)^4 + 19552*(q-16)^5 + 208*(q-16)^6
private def d_d5_r0_link4_0_1 (q:ℝ):ℝ := 98351292416 + 43821846016*(q-16) + 8367711456*(q-16)^2 + 887630874*(q-16)^3 + 56492592*(q-16)^4 + 2157168*(q-16)^5 + 45760*(q-16)^6 + 416*(q-16)^7
theorem d5_r0_link4_0_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c4 q 5) - lowerV q (r0c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link4_0_1 q*(upperS q (r0c4 q 5) - lowerV q (r0c5 q 5))=n_d5_r0_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link4_0_1,n_d5_r0_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link4_0_1 q := by unfold n_d5_r0_link4_0_1; positivity
  have hd:0<d_d5_r0_link4_0_1 q := by unfold d_d5_r0_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link4_1_0 (q:ℝ):ℝ := 83974373443334 + 48878129502354*(q-16) + 12644778606354*(q-16)^2 + 1908258451737*(q-16)^3 + 185136061213*(q-16)^4 + 11974782456*(q-16)^5 + 516377784*(q-16)^6 + 14315184*(q-16)^7 + 231504*(q-16)^8 + 1664*(q-16)^9
private def d_d5_r0_link4_1_0 (q:ℝ):ℝ := 3147241357312 + 1599001657344*(q-16) + 355410458624*(q-16)^2 + 45139610880*(q-16)^3 + 3583024692*(q-16)^4 + 182014560*(q-16)^5 + 5778656*(q-16)^6 + 104832*(q-16)^7 + 832*(q-16)^8
theorem d5_r0_link4_1_0 {q:ℝ} (hq:16≤q) : 0 < upperV q (r0c4 q 5) - lowerS q (r0c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link4_1_0 q*(upperV q (r0c4 q 5) - lowerS q (r0c5 q 5))=n_d5_r0_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link4_1_0,n_d5_r0_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link4_1_0 q := by unfold n_d5_r0_link4_1_0; positivity
  have hd:0<d_d5_r0_link4_1_0 q := by unfold d_d5_r0_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d5_r0_link4_1_1 (q:ℝ):ℝ := 5247103217446 + 2726259751604*(q-16) + 619757495244*(q-16)^2 + 80513189717*(q-16)^3 + 6537630528*(q-16)^4 + 339766648*(q-16)^5 + 11036896*(q-16)^6 + 204880*(q-16)^7 + 1664*(q-16)^8
private def d_d5_r0_link4_1_1 (q:ℝ):ℝ := 196702584832 + 87643692032*(q-16) + 16735422912*(q-16)^2 + 1775261748*(q-16)^3 + 112985184*(q-16)^4 + 4314336*(q-16)^5 + 91520*(q-16)^6 + 832*(q-16)^7
theorem d5_r0_link4_1_1 {q:ℝ} (hq:16≤q) : 0 < upperS q (r0c4 q 5) - lowerS q (r0c5 q 5) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-16 := by linarith
  have he:d_d5_r0_link4_1_1 q*(upperS q (r0c4 q 5) - lowerS q (r0c5 q 5))=n_d5_r0_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d5_r0_link4_1_1,n_d5_r0_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d5_r0_link4_1_1 q := by unfold n_d5_r0_link4_1_1; positivity
  have hd:0<d_d5_r0_link4_1_1 q := by unfold d_d5_r0_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d5_r0_start_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_start_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_finish_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_finish_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d5_r0_link4_1_1
