import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d4_r0_start_0 (q:ℝ):ℝ := 1653750426951934 + 122108137809048*(q-96) + 3863826265990*(q-96)^2 + 67919425408*(q-96)^3 + 716305661*(q-96)^4 + 4532434*(q-96)^5 + 15932*(q-96)^6 + 24*(q-96)^7
private def d_d4_r0_start_0 (q:ℝ):ℝ := 224889216046202880 + 18802221610696704*(q-96) + 687744200171520*(q-96)^2 + 14374933145088*(q-96)^3 + 187786308484*(q-96)^4 + 1570005476*(q-96)^5 + 8203848*(q-96)^6 + 24496*(q-96)^7 + 32*(q-96)^8
theorem d4_r0_start_0 {q:ℝ} (hq:96≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 4)))=n_d4_r0_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_start_0,n_d4_r0_start_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_start_0 q := by unfold n_d4_r0_start_0; positivity
  have hd:0<d_d4_r0_start_0 q := by unfold d_d4_r0_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_start_1 (q:ℝ):ℝ := 555207399845374 + 40952088384400*(q-96) + 1294491745210*(q-96)^2 + 22731577914*(q-96)^3 + 239492019*(q-96)^4 + 1513854*(q-96)^5 + 5316*(q-96)^6 + 8*(q-96)^7
private def d_d4_r0_start_1 (q:ℝ):ℝ := 2342596000481280 + 171454433439744*(q-96) + 5378018403456*(q-96)^2 + 93717861892*(q-96)^3 + 979879652*(q-96)^4 + 6147144*(q-96)^5 + 21424*(q-96)^6 + 32*(q-96)^7
theorem d4_r0_start_1 {q:ℝ} (hq:96≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 4)))=n_d4_r0_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_start_1,n_d4_r0_start_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_start_1 q := by unfold n_d4_r0_start_1; positivity
  have hd:0<d_d4_r0_start_1 q := by unfold d_d4_r0_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_finish_0 (q:ℝ):ℝ := 51795970062752998 + 3806461121199288*(q-96) + 119885650859610*(q-96)^2 + 2097672895478*(q-96)^3 + 22022008689*(q-96)^4 + 138715434*(q-96)^5 + 485420*(q-96)^6 + 728*(q-96)^7
private def d_d4_r0_finish_0 (q:ℝ):ℝ := 30453748006256640 + 2228907634716672*(q-96) + 69914239244928*(q-96)^2 + 1218332204596*(q-96)^3 + 12738435476*(q-96)^4 + 79912872*(q-96)^5 + 278512*(q-96)^6 + 416*(q-96)^7
theorem d4_r0_finish_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_finish_0 q*(upperV q (r0c5 q 4))=n_d4_r0_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_finish_0,n_d4_r0_finish_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_finish_0 q := by unfold n_d4_r0_finish_0; positivity
  have hd:0<d_d4_r0_finish_0 q := by unfold d_d4_r0_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_finish_1 (q:ℝ):ℝ := 468392742674278 + 29480276305012*(q-96) + 773104822235*(q-96)^2 + 10812865328*(q-96)^3 + 85067320*(q-96)^4 + 356928*(q-96)^5 + 624*(q-96)^6
private def d_d4_r0_finish_1 (q:ℝ):ℝ := 317226541731840 + 19913344718592*(q-96) + 520842651316*(q-96)^2 + 7265516180*(q-96)^3 + 57009576*(q-96)^4 + 238576*(q-96)^5 + 416*(q-96)^6
theorem d4_r0_finish_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_finish_1 q*(upperS q (r0c5 q 4))=n_d4_r0_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_finish_1,n_d4_r0_finish_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_finish_1 q := by unfold n_d4_r0_finish_1; positivity
  have hd:0<d_d4_r0_finish_1 q := by unfold d_d4_r0_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_first_0_0 (q:ℝ):ℝ := 5846680082401 + 369658773301*(q-96) + 9737829839*(q-96)^2 + 136805701*(q-96)^3 + 1081066*(q-96)^4 + 4556*(q-96)^5 + 8*(q-96)^6
private def d_d4_r0_first_0_0 (q:ℝ):ℝ := 591813726437376 + 43249912381440*(q-96) + 1354590922752*(q-96)^2 + 23569919616*(q-96)^3 + 246070079*(q-96)^4 + 1541382*(q-96)^5 + 5364*(q-96)^6 + 8*(q-96)^7
theorem d4_r0_first_0_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r0_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_first_0_0,n_d4_r0_first_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_first_0_0 q := by unfold n_d4_r0_first_0_0; positivity
  have hd:0<d_d4_r0_first_0_0 q := by unfold d_d4_r0_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_first_0_1 (q:ℝ):ℝ := 4068595057451138 + 298107213608812*(q-96) + 9360963472970*(q-96)^2 + 163302545328*(q-96)^3 + 1709280969*(q-96)^4 + 10734506*(q-96)^5 + 37452*(q-96)^6 + 56*(q-96)^7
private def d_d4_r0_first_0_1 (q:ℝ):ℝ := 2367254905749504 + 172999649525760*(q-96) + 5418363691008*(q-96)^2 + 94279678464*(q-96)^3 + 984280316*(q-96)^4 + 6165528*(q-96)^5 + 21456*(q-96)^6 + 32*(q-96)^7
theorem d4_r0_first_0_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerV q (Phi q 1 [] (etaPhi q 4)))=n_d4_r0_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_first_0_1,n_d4_r0_first_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_first_0_1 q := by unfold n_d4_r0_first_0_1; positivity
  have hd:0<d_d4_r0_first_0_1 q := by unfold d_d4_r0_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_first_1_0 (q:ℝ):ℝ := 542628467691650 + 40166375744620*(q-96) + 1274043692230*(q-96)^2 + 22447774916*(q-96)^3 + 237276471*(q-96)^4 + 1504630*(q-96)^5 + 5300*(q-96)^6 + 8*(q-96)^7
private def d_d4_r0_first_1_0 (q:ℝ):ℝ := 2367254905749504 + 172999649525760*(q-96) + 5418363691008*(q-96)^2 + 94279678464*(q-96)^3 + 984280316*(q-96)^4 + 6165528*(q-96)^5 + 21456*(q-96)^6 + 32*(q-96)^7
theorem d4_r0_first_1_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r0_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_first_1_0,n_d4_r0_first_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_first_1_0 q := by unfold n_d4_r0_first_1_0; positivity
  have hd:0<d_d4_r0_first_1_0 q := by unfold d_d4_r0_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_first_1_1 (q:ℝ):ℝ := 11947491679201 + 752617155061*(q-96) + 19754133400*(q-96)^2 + 276527510*(q-96)^3 + 2177404*(q-96)^4 + 9144*(q-96)^5 + 16*(q-96)^6
private def d_d4_r0_first_1_1 (q:ℝ):ℝ := 6164726317056 + 386304021504*(q-96) + 10086321888*(q-96)^2 + 140454143*(q-96)^3 + 1100166*(q-96)^4 + 4596*(q-96)^5 + 8*(q-96)^6
theorem d4_r0_first_1_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 4)) - lowerS q (Phi q 1 [] (etaPhi q 4)))=n_d4_r0_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_first_1_1,n_d4_r0_first_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_first_1_1 q := by unfold n_d4_r0_first_1_1; positivity
  have hd:0<d_d4_r0_first_1_1 q := by unfold d_d4_r0_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_last_0_0 (q:ℝ):ℝ := 5846680082401 + 369658773301*(q-96) + 9737829839*(q-96)^2 + 136805701*(q-96)^3 + 1081066*(q-96)^4 + 4556*(q-96)^5 + 8*(q-96)^6
private def d_d4_r0_last_0_0 (q:ℝ):ℝ := 591813726437376 + 43249912381440*(q-96) + 1354590922752*(q-96)^2 + 23569919616*(q-96)^3 + 246070079*(q-96)^4 + 1541382*(q-96)^5 + 5364*(q-96)^6 + 8*(q-96)^7
theorem d4_r0_last_0_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r0c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_last_0_0 q*(upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r0c0 q 4))=n_d4_r0_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_last_0_0,n_d4_r0_last_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_last_0_0 q := by unfold n_d4_r0_last_0_0; positivity
  have hd:0<d_d4_r0_last_0_0 q := by unfold d_d4_r0_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_last_0_1 (q:ℝ):ℝ := 4605439974228098 + 337907230473580*(q-96) + 10625338435170*(q-96)^2 + 185614239081*(q-96)^3 + 1945480178*(q-96)^4 + 12234588*(q-96)^5 + 42744*(q-96)^6 + 64*(q-96)^7
private def d_d4_r0_last_0_1 (q:ℝ):ℝ := 2367254905749504 + 172999649525760*(q-96) + 5418363691008*(q-96)^2 + 94279678464*(q-96)^3 + 984280316*(q-96)^4 + 6165528*(q-96)^5 + 21456*(q-96)^6 + 32*(q-96)^7
theorem d4_r0_last_0_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r0c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_last_0_1 q*(upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerV q (r0c0 q 4))=n_d4_r0_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_last_0_1,n_d4_r0_last_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_last_0_1 q := by unfold n_d4_r0_last_0_1; positivity
  have hd:0<d_d4_r0_last_0_1 q := by unfold d_d4_r0_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_last_1_0 (q:ℝ):ℝ := 5783550914690 + 366358879852*(q-96) + 9668730030*(q-96)^2 + 136081163*(q-96)^3 + 1077262*(q-96)^4 + 4548*(q-96)^5 + 8*(q-96)^6
private def d_d4_r0_last_1_0 (q:ℝ):ℝ := 2367254905749504 + 172999649525760*(q-96) + 5418363691008*(q-96)^2 + 94279678464*(q-96)^3 + 984280316*(q-96)^4 + 6165528*(q-96)^5 + 21456*(q-96)^6 + 32*(q-96)^7
theorem d4_r0_last_1_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r0c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_last_1_0 q*(upperV q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r0c0 q 4))=n_d4_r0_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_last_1_0,n_d4_r0_last_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_last_1_0 q := by unfold n_d4_r0_last_1_0; positivity
  have hd:0<d_d4_r0_last_1_0 q := by unfold d_d4_r0_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_last_1_1 (q:ℝ):ℝ := 11947491679201 + 752617155061*(q-96) + 19754133400*(q-96)^2 + 276527510*(q-96)^3 + 2177404*(q-96)^4 + 9144*(q-96)^5 + 16*(q-96)^6
private def d_d4_r0_last_1_1 (q:ℝ):ℝ := 6164726317056 + 386304021504*(q-96) + 10086321888*(q-96)^2 + 140454143*(q-96)^3 + 1100166*(q-96)^4 + 4596*(q-96)^5 + 8*(q-96)^6
theorem d4_r0_last_1_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r0c0 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_last_1_1 q*(upperS q (Phi q (-2 + ((1/4:ℝ) * q)) [] (etaPhi q 4)) - lowerS q (r0c0 q 4))=n_d4_r0_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_last_1_1,n_d4_r0_last_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_last_1_1 q := by unfold n_d4_r0_last_1_1; positivity
  have hd:0<d_d4_r0_last_1_1 q := by unfold d_d4_r0_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link0_0_0 (q:ℝ):ℝ := 30069939896450 + 1893323084140*(q-96) + 49657858354*(q-96)^2 + 694440015*(q-96)^3 + 5461238*(q-96)^4 + 22900*(q-96)^5 + 40*(q-96)^6
private def d_d4_r0_link0_0_0 (q:ℝ):ℝ := 227256470951952384 + 18975221260222464*(q-96) + 693162563862528*(q-96)^2 + 14469212823552*(q-96)^3 + 188770588800*(q-96)^4 + 1576171004*(q-96)^5 + 8225304*(q-96)^6 + 24528*(q-96)^7 + 32*(q-96)^8
theorem d4_r0_link0_0_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c0 q 4) - lowerV q (r0c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link0_0_0 q*(upperV q (r0c0 q 4) - lowerV q (r0c1 q 4))=n_d4_r0_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link0_0_0,n_d4_r0_link0_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link0_0_0 q := by unfold n_d4_r0_link0_0_0; positivity
  have hd:0<d_d4_r0_link0_0_0 q := by unfold d_d4_r0_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link0_0_1 (q:ℝ):ℝ := 442249778314633154 + 37052546166938474*(q-96) + 1358149434760330*(q-96)^2 + 28447232980313*(q-96)^3 + 372403324911*(q-96)^4 + 3120096902*(q-96)^5 + 16338180*(q-96)^6 + 48888*(q-96)^7 + 64*(q-96)^8
private def d_d4_r0_link0_0_1 (q:ℝ):ℝ := 227256470951952384 + 18975221260222464*(q-96) + 693162563862528*(q-96)^2 + 14469212823552*(q-96)^3 + 188770588800*(q-96)^4 + 1576171004*(q-96)^5 + 8225304*(q-96)^6 + 24528*(q-96)^7 + 32*(q-96)^8
theorem d4_r0_link0_0_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c0 q 4) - lowerV q (r0c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link0_0_1 q*(upperS q (r0c0 q 4) - lowerV q (r0c1 q 4))=n_d4_r0_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link0_0_1,n_d4_r0_link0_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link0_0_1 q := by unfold n_d4_r0_link0_0_1; positivity
  have hd:0<d_d4_r0_link0_0_1 q := by unfold d_d4_r0_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link0_1_0 (q:ℝ):ℝ := 192025063298 + 10045794228*(q-96) + 210148437*(q-96)^2 + 2197330*(q-96)^3 + 11484*(q-96)^4 + 24*(q-96)^5
private def d_d4_r0_link0_1_0 (q:ℝ):ℝ := 1183627452874752 + 86499824762880*(q-96) + 2709181845504*(q-96)^2 + 47139839232*(q-96)^3 + 492140158*(q-96)^4 + 3082764*(q-96)^5 + 10728*(q-96)^6 + 16*(q-96)^7
theorem d4_r0_link0_1_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c0 q 4) - lowerS q (r0c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link0_1_0 q*(upperV q (r0c0 q 4) - lowerS q (r0c1 q 4))=n_d4_r0_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link0_1_0,n_d4_r0_link0_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link0_1_0 q := by unfold n_d4_r0_link0_1_0; positivity
  have hd:0<d_d4_r0_link0_1_0 q := by unfold d_d4_r0_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link0_1_1 (q:ℝ):ℝ := 4606839345696770 + 337980482716416*(q-96) + 10626872232020*(q-96)^2 + 185630296797*(q-96)^3 + 1945564234*(q-96)^4 + 12234764*(q-96)^5 + 42744*(q-96)^6 + 64*(q-96)^7
private def d_d4_r0_link0_1_1 (q:ℝ):ℝ := 2367254905749504 + 172999649525760*(q-96) + 5418363691008*(q-96)^2 + 94279678464*(q-96)^3 + 984280316*(q-96)^4 + 6165528*(q-96)^5 + 21456*(q-96)^6 + 32*(q-96)^7
theorem d4_r0_link0_1_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c0 q 4) - lowerS q (r0c1 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link0_1_1 q*(upperS q (r0c0 q 4) - lowerS q (r0c1 q 4))=n_d4_r0_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link0_1_1,n_d4_r0_link0_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link0_1_1 q := by unfold n_d4_r0_link0_1_1; positivity
  have hd:0<d_d4_r0_link0_1_1 q := by unfold d_d4_r0_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link1_0_0 (q:ℝ):ℝ := 5817766909921 + 368450887477*(q-96) + 9718907087*(q-96)^2 + 136673949*(q-96)^3 + 1080722*(q-96)^4 + 4556*(q-96)^5 + 8*(q-96)^6
private def d_d4_r0_link1_0_0 (q:ℝ):ℝ := 56814117737988096 + 4743805315055616*(q-96) + 173290640965632*(q-96)^2 + 3617303205888*(q-96)^3 + 47192647200*(q-96)^4 + 394042751*(q-96)^5 + 2056326*(q-96)^6 + 6132*(q-96)^7 + 8*(q-96)^8
theorem d4_r0_link1_0_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c1 q 4) - lowerV q (r0c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link1_0_0 q*(upperV q (r0c1 q 4) - lowerV q (r0c2 q 4))=n_d4_r0_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link1_0_0,n_d4_r0_link1_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link1_0_0 q := by unfold n_d4_r0_link1_0_0; positivity
  have hd:0<d_d4_r0_link1_0_0 q := by unfold d_d4_r0_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link1_0_1 (q:ℝ):ℝ := 4605324321538178 + 337902398930284*(q-96) + 10625262744162*(q-96)^2 + 185613712073*(q-96)^3 + 1945478802*(q-96)^4 + 12234588*(q-96)^5 + 42744*(q-96)^6 + 64*(q-96)^7
private def d_d4_r0_link1_0_1 (q:ℝ):ℝ := 227256470951952384 + 18975221260222464*(q-96) + 693162563862528*(q-96)^2 + 14469212823552*(q-96)^3 + 188770588800*(q-96)^4 + 1576171004*(q-96)^5 + 8225304*(q-96)^6 + 24528*(q-96)^7 + 32*(q-96)^8
theorem d4_r0_link1_0_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c1 q 4) - lowerV q (r0c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link1_0_1 q*(upperS q (r0c1 q 4) - lowerV q (r0c2 q 4))=n_d4_r0_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link1_0_1,n_d4_r0_link1_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link1_0_1 q := by unfold n_d4_r0_link1_0_1; positivity
  have hd:0<d_d4_r0_link1_0_1 q := by unfold d_d4_r0_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link1_1_0 (q:ℝ):ℝ := 5667898224770 + 361527336556*(q-96) + 9593039022*(q-96)^2 + 135554155*(q-96)^3 + 1075886*(q-96)^4 + 4548*(q-96)^5 + 8*(q-96)^6
private def d_d4_r0_link1_1_0 (q:ℝ):ℝ := 227256470951952384 + 18975221260222464*(q-96) + 693162563862528*(q-96)^2 + 14469212823552*(q-96)^3 + 188770588800*(q-96)^4 + 1576171004*(q-96)^5 + 8225304*(q-96)^6 + 24528*(q-96)^7 + 32*(q-96)^8
theorem d4_r0_link1_1_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c1 q 4) - lowerS q (r0c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link1_1_0 q*(upperV q (r0c1 q 4) - lowerS q (r0c2 q 4))=n_d4_r0_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link1_1_0,n_d4_r0_link1_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link1_1_0 q := by unfold n_d4_r0_link1_1_0; positivity
  have hd:0<d_d4_r0_link1_1_0 q := by unfold d_d4_r0_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link1_1_1 (q:ℝ):ℝ := 11947190500321 + 752607710197*(q-96) + 19754034672*(q-96)^2 + 276527166*(q-96)^3 + 2177404*(q-96)^4 + 9144*(q-96)^5 + 16*(q-96)^6
private def d_d4_r0_link1_1_1 (q:ℝ):ℝ := 591813726437376 + 43249912381440*(q-96) + 1354590922752*(q-96)^2 + 23569919616*(q-96)^3 + 246070079*(q-96)^4 + 1541382*(q-96)^5 + 5364*(q-96)^6 + 8*(q-96)^7
theorem d4_r0_link1_1_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c1 q 4) - lowerS q (r0c2 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link1_1_1 q*(upperS q (r0c1 q 4) - lowerS q (r0c2 q 4))=n_d4_r0_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link1_1_1,n_d4_r0_link1_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link1_1_1 q := by unfold n_d4_r0_link1_1_1; positivity
  have hd:0<d_d4_r0_link1_1_1 q := by unfold d_d4_r0_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link2_0_0 (q:ℝ):ℝ := 69206310489709 + 4453538763313*(q-96) + 119303559657*(q-96)^2 + 1703035029*(q-96)^3 + 13663470*(q-96)^4 + 58420*(q-96)^5 + 104*(q-96)^6
private def d_d4_r0_link2_0_0 (q:ℝ):ℝ := 738583530593845248 + 61669469095723008*(q-96) + 2252778332553216*(q-96)^2 + 47024941676544*(q-96)^3 + 613504413600*(q-96)^4 + 5122555763*(q-96)^5 + 26732238*(q-96)^6 + 79716*(q-96)^7 + 104*(q-96)^8
theorem d4_r0_link2_0_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c2 q 4) - lowerV q (r0c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link2_0_0 q*(upperV q (r0c2 q 4) - lowerV q (r0c3 q 4))=n_d4_r0_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link2_0_0,n_d4_r0_link2_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link2_0_0 q := by unfold n_d4_r0_link2_0_0; positivity
  have hd:0<d_d4_r0_link2_0_0 q := by unfold d_d4_r0_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link2_0_1 (q:ℝ):ℝ := 60160744084371098 + 4411299239716732*(q-96) + 138621089395526*(q-96)^2 + 2419948867897*(q-96)^3 + 25346690338*(q-96)^4 + 159284988*(q-96)^5 + 556088*(q-96)^6 + 832*(q-96)^7
private def d_d4_r0_link2_0_1 (q:ℝ):ℝ := 2954334122375380992 + 246677876382892032*(q-96) + 9011113330212864*(q-96)^2 + 188099766706176*(q-96)^3 + 2454017654400*(q-96)^4 + 20490223052*(q-96)^5 + 106928952*(q-96)^6 + 318864*(q-96)^7 + 416*(q-96)^8
theorem d4_r0_link2_0_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c2 q 4) - lowerV q (r0c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link2_0_1 q*(upperS q (r0c2 q 4) - lowerV q (r0c3 q 4))=n_d4_r0_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link2_0_1,n_d4_r0_link2_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link2_0_1 q := by unfold n_d4_r0_link2_0_1; positivity
  have hd:0<d_d4_r0_link2_0_1 q := by unfold d_d4_r0_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link2_1_0 (q:ℝ):ℝ := 60003800426882714 + 4401429799557244*(q-96) + 138362491113298*(q-96)^2 + 2416335159435*(q-96)^3 + 25318285078*(q-96)^4 + 159165908*(q-96)^5 + 555880*(q-96)^6 + 832*(q-96)^7
private def d_d4_r0_link2_1_0 (q:ℝ):ℝ := 2954334122375380992 + 246677876382892032*(q-96) + 9011113330212864*(q-96)^2 + 188099766706176*(q-96)^3 + 2454017654400*(q-96)^4 + 20490223052*(q-96)^5 + 106928952*(q-96)^6 + 318864*(q-96)^7 + 416*(q-96)^8
theorem d4_r0_link2_1_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c2 q 4) - lowerS q (r0c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link2_1_0 q*(upperV q (r0c2 q 4) - lowerS q (r0c3 q 4))=n_d4_r0_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link2_1_0,n_d4_r0_link2_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link2_1_0 q := by unfold n_d4_r0_link2_1_0; positivity
  have hd:0<d_d4_r0_link2_1_0 q := by unfold d_d4_r0_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link2_1_1 (q:ℝ):ℝ := 312207602263789 + 19651261654077*(q-96) + 515368019932*(q-96)^2 + 7208332832*(q-96)^3 + 56710912*(q-96)^4 + 237952*(q-96)^5 + 416*(q-96)^6
private def d_d4_r0_link2_1_1 (q:ℝ):ℝ := 7693578443685888 + 562248860958720*(q-96) + 17609681995776*(q-96)^2 + 306408955008*(q-96)^3 + 3198911027*(q-96)^4 + 20037966*(q-96)^5 + 69732*(q-96)^6 + 104*(q-96)^7
theorem d4_r0_link2_1_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c2 q 4) - lowerS q (r0c3 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link2_1_1 q*(upperS q (r0c2 q 4) - lowerS q (r0c3 q 4))=n_d4_r0_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link2_1_1,n_d4_r0_link2_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link2_1_1 q := by unfold n_d4_r0_link2_1_1; positivity
  have hd:0<d_d4_r0_link2_1_1 q := by unfold d_d4_r0_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link3_0_0 (q:ℝ):ℝ := 165872152675994 + 11180855745148*(q-96) + 312385582282*(q-96)^2 + 4633704989*(q-96)^3 + 38508226*(q-96)^4 + 170076*(q-96)^5 + 312*(q-96)^6
private def d_d4_r0_link3_0_0 (q:ℝ):ℝ := 2954334122375380992 + 246677876382892032*(q-96) + 9011113330212864*(q-96)^2 + 188099766706176*(q-96)^3 + 2454017654400*(q-96)^4 + 20490223052*(q-96)^5 + 106928952*(q-96)^6 + 318864*(q-96)^7 + 416*(q-96)^8
theorem d4_r0_link3_0_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c3 q 4) - lowerV q (r0c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link3_0_0 q*(upperV q (r0c3 q 4) - lowerV q (r0c4 q 4))=n_d4_r0_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link3_0_0,n_d4_r0_link3_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link3_0_0 q := by unfold n_d4_r0_link3_0_0; positivity
  have hd:0<d_d4_r0_link3_0_0 q := by unfold d_d4_r0_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link3_0_1 (q:ℝ):ℝ := 489451082138 + 29228140452*(q-96) + 686739179*(q-96)^2 + 7964030*(q-96)^3 + 45700*(q-96)^4 + 104*(q-96)^5
private def d_d4_r0_link3_0_1 (q:ℝ):ℝ := 15387156887371776 + 1124497721917440*(q-96) + 35219363991552*(q-96)^2 + 612817910016*(q-96)^3 + 6397822054*(q-96)^4 + 40075932*(q-96)^5 + 139464*(q-96)^6 + 208*(q-96)^7
theorem d4_r0_link3_0_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c3 q 4) - lowerV q (r0c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link3_0_1 q*(upperS q (r0c3 q 4) - lowerV q (r0c4 q 4))=n_d4_r0_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link3_0_1,n_d4_r0_link3_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link3_0_1 q := by unfold n_d4_r0_link3_0_1; positivity
  have hd:0<d_d4_r0_link3_0_1 q := by unfold d_d4_r0_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link3_1_0 (q:ℝ):ℝ := 5733955489905368282 + 480565257913052258*(q-96) + 17620914610054594*(q-96)^2 + 369204120434283*(q-96)^3 + 4834870122553*(q-96)^4 + 40521295162*(q-96)^5 + 212257084*(q-96)^6 + 635336*(q-96)^7 + 832*(q-96)^8
private def d_d4_r0_link3_1_0 (q:ℝ):ℝ := 2954334122375380992 + 246677876382892032*(q-96) + 9011113330212864*(q-96)^2 + 188099766706176*(q-96)^3 + 2454017654400*(q-96)^4 + 20490223052*(q-96)^5 + 106928952*(q-96)^6 + 318864*(q-96)^7 + 416*(q-96)^8
theorem d4_r0_link3_1_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c3 q 4) - lowerS q (r0c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link3_1_0 q*(upperV q (r0c3 q 4) - lowerS q (r0c4 q 4))=n_d4_r0_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link3_1_0,n_d4_r0_link3_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link3_1_0 q := by unfold n_d4_r0_link3_1_0; positivity
  have hd:0<d_d4_r0_link3_1_0 q := by unfold d_d4_r0_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link3_1_1 (q:ℝ):ℝ := 59727954087088154 + 4383674100784896*(q-96) + 137886650353028*(q-96)^2 + 2409538947379*(q-96)^3 + 25263722598*(q-96)^4 + 158932436*(q-96)^5 + 555464*(q-96)^6 + 832*(q-96)^7
private def d_d4_r0_link3_1_1 (q:ℝ):ℝ := 30774313774743552 + 2248995443834880*(q-96) + 70438727983104*(q-96)^2 + 1225635820032*(q-96)^3 + 12795644108*(q-96)^4 + 80151864*(q-96)^5 + 278928*(q-96)^6 + 416*(q-96)^7
theorem d4_r0_link3_1_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c3 q 4) - lowerS q (r0c4 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link3_1_1 q*(upperS q (r0c3 q 4) - lowerS q (r0c4 q 4))=n_d4_r0_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link3_1_1,n_d4_r0_link3_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link3_1_1 q := by unfold n_d4_r0_link3_1_1; positivity
  have hd:0<d_d4_r0_link3_1_1 q := by unfold d_d4_r0_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link4_0_0 (q:ℝ):ℝ := 231455296652954 + 14603835628156*(q-96) + 383847478474*(q-96)^2 + 5379660317*(q-96)^3 + 42401538*(q-96)^4 + 178204*(q-96)^5 + 312*(q-96)^6
private def d_d4_r0_link4_0_0 (q:ℝ):ℝ := 30774313774743552 + 2248995443834880*(q-96) + 70438727983104*(q-96)^2 + 1225635820032*(q-96)^3 + 12795644108*(q-96)^4 + 80151864*(q-96)^5 + 278928*(q-96)^6 + 416*(q-96)^7
theorem d4_r0_link4_0_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c4 q 4) - lowerV q (r0c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link4_0_0 q*(upperV q (r0c4 q 4) - lowerV q (r0c5 q 4))=n_d4_r0_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link4_0_0,n_d4_r0_link4_0_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link4_0_0 q := by unfold n_d4_r0_link4_0_0; positivity
  have hd:0<d_d4_r0_link4_0_0 q := by unfold d_d4_r0_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link4_0_1 (q:ℝ):ℝ := 831029957018 + 43498047396*(q-96) + 910291691*(q-96)^2 + 9520542*(q-96)^3 + 49764*(q-96)^4 + 104*(q-96)^5
private def d_d4_r0_link4_0_1 (q:ℝ):ℝ := 160282884243456 + 10043904559104*(q-96) + 262244369088*(q-96)^2 + 3651807718*(q-96)^3 + 28604316*(q-96)^4 + 119496*(q-96)^5 + 208*(q-96)^6
theorem d4_r0_link4_0_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c4 q 4) - lowerV q (r0c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link4_0_1 q*(upperS q (r0c4 q 4) - lowerV q (r0c5 q 4))=n_d4_r0_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link4_0_1,n_d4_r0_link4_0_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link4_0_1 q := by unfold n_d4_r0_link4_0_1; positivity
  have hd:0<d_d4_r0_link4_0_1 q := by unfold d_d4_r0_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link4_1_0 (q:ℝ):ℝ := 5734021073049345242 + 480568680892935266*(q-96) + 17620986071950786*(q-96)^2 + 369204866389611*(q-96)^3 + 4834874015865*(q-96)^4 + 40521303290*(q-96)^5 + 212257084*(q-96)^6 + 635336*(q-96)^7 + 832*(q-96)^8
private def d_d4_r0_link4_1_0 (q:ℝ):ℝ := 30774313774743552 + 2248995443834880*(q-96) + 70438727983104*(q-96)^2 + 1225635820032*(q-96)^3 + 12795644108*(q-96)^4 + 80151864*(q-96)^5 + 278928*(q-96)^6 + 416*(q-96)^7
theorem d4_r0_link4_1_0 {q:ℝ} (hq:96≤q) : 0 < upperV q (r0c4 q 4) - lowerS q (r0c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link4_1_0 q*(upperV q (r0c4 q 4) - lowerS q (r0c5 q 4))=n_d4_r0_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link4_1_0,n_d4_r0_link4_1_0,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link4_1_0 q := by unfold n_d4_r0_link4_1_0; positivity
  have hd:0<d_d4_r0_link4_1_0 q := by unfold d_d4_r0_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d4_r0_link4_1_1 (q:ℝ):ℝ := 59728637244837914 + 4383702640598784*(q-96) + 137887097458052*(q-96)^2 + 2409542060403*(q-96)^3 + 25263730726*(q-96)^4 + 158932436*(q-96)^5 + 555464*(q-96)^6 + 832*(q-96)^7
private def d_d4_r0_link4_1_1 (q:ℝ):ℝ := 320565768486912 + 20087809118208*(q-96) + 524488738176*(q-96)^2 + 7303615436*(q-96)^3 + 57208632*(q-96)^4 + 238992*(q-96)^5 + 416*(q-96)^6
theorem d4_r0_link4_1_1 {q:ℝ} (hq:96≤q) : 0 < upperS q (r0c4 q 4) - lowerS q (r0c5 q 4) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-96 := by linarith
  have he:d_d4_r0_link4_1_1 q*(upperS q (r0c4 q 4) - lowerS q (r0c5 q 4))=n_d4_r0_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r0c0,r0c1,r0c2,r0c3,r0c4,r0c5,d_d4_r0_link4_1_1,n_d4_r0_link4_1_1,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    ring
  have hn:0<n_d4_r0_link4_1_1 q := by unfold n_d4_r0_link4_1_1; positivity
  have hd:0<d_d4_r0_link4_1_1 q := by unfold d_d4_r0_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d4_r0_start_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_start_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_finish_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_finish_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d4_r0_link4_1_1
