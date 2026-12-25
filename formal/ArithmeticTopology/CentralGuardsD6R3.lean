import ArithmeticTopology.CentralGuardCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.CentralGuards
open PronicFixedCells PronicCentralCells CentralGuardCells

private def n_d6_r3_start_0 (q:ℝ):ℝ := 82939700699 + 77367551150*(q-11) + 31862749968*(q-11)^2 + 7611634096*(q-11)^3 + 1163279071*(q-11)^4 + 118023198*(q-11)^5 + 7953304*(q-11)^6 + 343408*(q-11)^7 + 8624*(q-11)^8 + 96*(q-11)^9
private def d_d6_r3_start_0 (q:ℝ):ℝ := 4*q^4*(q - 1)*(2*q - 1)^5
theorem d6_r3_start_0 {q:ℝ} (hq:11≤q) : 0 < (-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_start_0 q*((-1/2)-lowerV q (Phi q 0 [] (etaPhi q 6)))=n_d6_r3_start_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_start_0,n_d6_r3_start_0]
    ring
  have hn:0<n_d6_r3_start_0 q := by unfold n_d6_r3_start_0; positivity
  have hd:0<d_d6_r3_start_0 q := by unfold d_d6_r3_start_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_start_1 (q:ℝ):ℝ := 29969112919 + 27643150592*(q-11) + 11266768490*(q-11)^2 + 2665461466*(q-11)^3 + 403638081*(q-11)^4 + 40596218*(q-11)^5 + 2712968*(q-11)^6 + 116208*(q-11)^7 + 2896*(q-11)^8 + 32*(q-11)^9
private def d_d6_r3_start_1 (q:ℝ):ℝ := 4*q^3*(q - 1)*(2*q - 1)^5
theorem d6_r3_start_1 {q:ℝ} (hq:11≤q) : 0 < (-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_start_1 q*((-1/2)-lowerS q (Phi q 0 [] (etaPhi q 6)))=n_d6_r3_start_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_start_1,n_d6_r3_start_1]
    ring
  have hn:0<n_d6_r3_start_1 q := by unfold n_d6_r3_start_1; positivity
  have hd:0<d_d6_r3_start_1 q := by unfold d_d6_r3_start_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_finish_0 (q:ℝ):ℝ := 3789628889493 + 3316599820488*(q-11) + 1289594043234*(q-11)^2 + 292403726358*(q-11)^3 + 42607493595*(q-11)^4 + 4137719326*(q-11)^5 + 267800728*(q-11)^6 + 11139024*(q-11)^7 + 270192*(q-11)^8 + 2912*(q-11)^9
private def d_d6_r3_finish_0 (q:ℝ):ℝ := 52*q^3*(q - 1)*(2*q - 1)^5
theorem d6_r3_finish_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c8 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_finish_0 q*(upperV q (r3c8 q 6))=n_d6_r3_finish_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_finish_0,n_d6_r3_finish_0]
    ring
  have hn:0<n_d6_r3_finish_0 q := by unfold n_d6_r3_finish_0; positivity
  have hd:0<d_d6_r3_finish_0 q := by unfold d_d6_r3_finish_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_finish_1 (q:ℝ):ℝ := 332396788533 + 256829347722*(q-11) + 86791134207*(q-11)^2 + 16754767332*(q-11)^3 + 2020948020*(q-11)^4 + 155965056*(q-11)^5 + 7520656*(q-11)^6 + 207168*(q-11)^7 + 2496*(q-11)^8
private def d_d6_r3_finish_1 (q:ℝ):ℝ := 52*q^2*(q - 1)*(2*q - 1)^5
theorem d6_r3_finish_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c8 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_finish_1 q*(upperS q (r3c8 q 6))=n_d6_r3_finish_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_finish_1,n_d6_r3_finish_1]
    ring
  have hn:0<n_d6_r3_finish_1 q := by unfold n_d6_r3_finish_1; positivity
  have hd:0<d_d6_r3_finish_1 q := by unfold d_d6_r3_finish_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_first_0_0 (q:ℝ):ℝ := 3183341404 + 2570034210*(q-11) + 905003040*(q-11)^2 + 181629005*(q-11)^3 + 22729770*(q-11)^4 + 1816680*(q-11)^5 + 90576*(q-11)^6 + 2576*(q-11)^7 + 32*(q-11)^8
private def d_d6_r3_first_0_0 (q:ℝ):ℝ := q^4*(2*q - 1)^5
theorem d6_r3_first_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_first_0_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r3_first_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_first_0_0,n_d6_r3_first_0_0]
    ring
  have hn:0<n_d6_r3_first_0_0 q := by unfold n_d6_r3_first_0_0; positivity
  have hd:0<d_d6_r3_first_0_0 q := by unfold d_d6_r3_first_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_first_0_1 (q:ℝ):ℝ := 352689848755 + 302218288674*(q-11) + 115058106732*(q-11)^2 + 25543708112*(q-11)^3 + 3644341827*(q-11)^4 + 346510598*(q-11)^5 + 21957112*(q-11)^6 + 894128*(q-11)^7 + 21232*(q-11)^8 + 224*(q-11)^9
private def d_d6_r3_first_0_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r3_first_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_first_0_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerV q (Phi q 1 [] (etaPhi q 6)))=n_d6_r3_first_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_first_0_1,n_d6_r3_first_0_1]
    ring
  have hn:0<n_d6_r3_first_0_1 q := by unfold n_d6_r3_first_0_1; positivity
  have hd:0<d_d6_r3_first_0_1 q := by unfold d_d6_r3_first_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_first_1_0 (q:ℝ):ℝ := 17638370917 + 18496959090*(q-11) + 8303040552*(q-11)^2 + 2117585252*(q-11)^3 + 340452861*(q-11)^4 + 35941802*(q-11)^5 + 2499144*(q-11)^6 + 110608*(q-11)^7 + 2832*(q-11)^8 + 32*(q-11)^9
private def d_d6_r3_first_1_0 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r3_first_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_first_1_0 q*(upperV q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r3_first_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_first_1_0,n_d6_r3_first_1_0]
    ring
  have hn:0<n_d6_r3_first_1_0 q := by unfold n_d6_r3_first_1_0; positivity
  have hd:0<d_d6_r3_first_1_0 q := by unfold d_d6_r3_first_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_first_1_1 (q:ℝ):ℝ := 8127155774 + 6316511087*(q-11) + 2147161154*(q-11)^2 + 416957562*(q-11)^3 + 50591940*(q-11)^4 + 3927680*(q-11)^5 + 190528*(q-11)^6 + 5280*(q-11)^7 + 64*(q-11)^8
private def d_d6_r3_first_1_1 (q:ℝ):ℝ := q^3*(2*q - 1)^5
theorem d6_r3_first_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_first_1_1 q*(upperS q (Phi q 0 [] (etaPhi q 6)) - lowerS q (Phi q 1 [] (etaPhi q 6)))=n_d6_r3_first_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_first_1_1,n_d6_r3_first_1_1]
    ring
  have hn:0<n_d6_r3_first_1_1 q := by unfold n_d6_r3_first_1_1; positivity
  have hd:0<d_d6_r3_first_1_1 q := by unfold d_d6_r3_first_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_last_0_0 (q:ℝ):ℝ := 3183341404 + 2570034210*(q-11) + 905003040*(q-11)^2 + 181629005*(q-11)^3 + 22729770*(q-11)^4 + 1816680*(q-11)^5 + 90576*(q-11)^6 + 2576*(q-11)^7 + 32*(q-11)^8
private def d_d6_r3_last_0_0 (q:ℝ):ℝ := q^4*(2*q - 1)^5
theorem d6_r3_last_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r3c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_last_0_0 q*(upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r3c0 q 6))=n_d6_r3_last_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_last_0_0,n_d6_r3_last_0_0]
    ring
  have hn:0<n_d6_r3_last_0_0 q := by unfold n_d6_r3_last_0_0; positivity
  have hd:0<d_d6_r3_last_0_0 q := by unfold d_d6_r3_last_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_last_0_1 (q:ℝ):ℝ := 352689848755 + 307160050884*(q-11) + 118804005273*(q-11)^2 + 26785811954*(q-11)^3 + 3879668688*(q-11)^4 + 374372768*(q-11)^5 + 24068112*(q-11)^6 + 994080*(q-11)^7 + 23936*(q-11)^8 + 256*(q-11)^9
private def d_d6_r3_last_0_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r3_last_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r3c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_last_0_1 q*(upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerV q (r3c0 q 6))=n_d6_r3_last_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_last_0_1,n_d6_r3_last_0_1]
    ring
  have hn:0<n_d6_r3_last_0_1 q := by unfold n_d6_r3_last_0_1; positivity
  have hd:0<d_d6_r3_last_0_1 q := by unfold d_d6_r3_last_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_last_1_0 (q:ℝ):ℝ := 17638370917 + 13555196880*(q-11) + 4557142011*(q-11)^2 + 875481410*(q-11)^3 + 105126000*(q-11)^4 + 8079632*(q-11)^5 + 388144*(q-11)^6 + 10656*(q-11)^7 + 128*(q-11)^8
private def d_d6_r3_last_1_0 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r3_last_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r3c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_last_1_0 q*(upperV q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r3c0 q 6))=n_d6_r3_last_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_last_1_0,n_d6_r3_last_1_0]
    ring
  have hn:0<n_d6_r3_last_1_0 q := by unfold n_d6_r3_last_1_0; positivity
  have hd:0<d_d6_r3_last_1_0 q := by unfold d_d6_r3_last_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_last_1_1 (q:ℝ):ℝ := 8127155774 + 6316511087*(q-11) + 2147161154*(q-11)^2 + 416957562*(q-11)^3 + 50591940*(q-11)^4 + 3927680*(q-11)^5 + 190528*(q-11)^6 + 5280*(q-11)^7 + 64*(q-11)^8
private def d_d6_r3_last_1_1 (q:ℝ):ℝ := q^3*(2*q - 1)^5
theorem d6_r3_last_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r3c0 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_last_1_1 q*(upperS q (Phi q ((-11/4:ℝ) + ((1/4:ℝ) * q)) [] (etaPhi q 6)) - lowerS q (r3c0 q 6))=n_d6_r3_last_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_last_1_1,n_d6_r3_last_1_1]
    ring
  have hn:0<n_d6_r3_last_1_1 q := by unfold n_d6_r3_last_1_1; positivity
  have hd:0<d_d6_r3_last_1_1 q := by unfold d_d6_r3_last_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link0_0_0 (q:ℝ):ℝ := 22489838087 + 17267439997*(q-11) + 5794544541*(q-11)^2 + 1110516559*(q-11)^3 + 132981386*(q-11)^4 + 10190632*(q-11)^5 + 488096*(q-11)^6 + 13360*(q-11)^7 + 160*(q-11)^8
private def d_d6_r3_link0_0_0 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r3_link0_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c0 q 6) - lowerV q (r3c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link0_0_0 q*(upperV q (r3c0 q 6) - lowerV q (r3c1 q 6))=n_d6_r3_link0_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link0_0_0,n_d6_r3_link0_0_0]
    ring
  have hn:0<n_d6_r3_link0_0_0 q := by unfold n_d6_r3_link0_0_0; positivity
  have hd:0<d_d6_r3_link0_0_0 q := by unfold d_d6_r3_link0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link0_0_1 (q:ℝ):ℝ := 1989724344928 + 1903744781132*(q-11) + 819667273020*(q-11)^2 + 209134781099*(q-11)^3 + 35017882966*(q-11)^4 + 4020719724*(q-11)^5 + 320599960*(q-11)^6 + 17529744*(q-11)^7 + 629024*(q-11)^8 + 13376*(q-11)^9 + 128*(q-11)^10
private def d_d6_r3_link0_0_1 (q:ℝ):ℝ := 2*q^5*(2*q - 1)^5
theorem d6_r3_link0_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c0 q 6) - lowerV q (r3c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link0_0_1 q*(upperS q (r3c0 q 6) - lowerV q (r3c1 q 6))=n_d6_r3_link0_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link0_0_1,n_d6_r3_link0_0_1]
    ring
  have hn:0<n_d6_r3_link0_0_1 q := by unfold n_d6_r3_link0_0_1; positivity
  have hd:0<d_d6_r3_link0_0_1 q := by unfold d_d6_r3_link0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link0_1_0 (q:ℝ):ℝ := 1469845709 + 970395780*(q-11) + 274226667*(q-11)^2 + 43016158*(q-11)^3 + 4046280*(q-11)^4 + 228272*(q-11)^5 + 7152*(q-11)^6 + 96*(q-11)^7
private def d_d6_r3_link0_1_0 (q:ℝ):ℝ := 2*q^4*(2*q - 1)^5
theorem d6_r3_link0_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c0 q 6) - lowerS q (r3c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link0_1_0 q*(upperV q (r3c0 q 6) - lowerS q (r3c1 q 6))=n_d6_r3_link0_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link0_1_0,n_d6_r3_link0_1_0]
    ring
  have hn:0<n_d6_r3_link0_1_0 q := by unfold n_d6_r3_link0_1_0; positivity
  have hd:0<d_d6_r3_link0_1_0 q := by unfold d_d6_r3_link0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link0_1_1 (q:ℝ):ℝ := 362663223397 + 313804299768*(q-11) + 120700861815*(q-11)^2 + 27086635694*(q-11)^3 + 3908290848*(q-11)^4 + 376006592*(q-11)^5 + 24119920*(q-11)^6 + 994784*(q-11)^7 + 23936*(q-11)^8 + 256*(q-11)^9
private def d_d6_r3_link0_1_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r3_link0_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c0 q 6) - lowerS q (r3c1 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link0_1_1 q*(upperS q (r3c0 q 6) - lowerS q (r3c1 q 6))=n_d6_r3_link0_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link0_1_1,n_d6_r3_link0_1_1]
    ring
  have hn:0<n_d6_r3_link0_1_1 q := by unfold n_d6_r3_link0_1_1; positivity
  have hd:0<d_d6_r3_link0_1_1 q := by unfold d_d6_r3_link0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link1_0_0 (q:ℝ):ℝ := 3160767644 + 2561620354*(q-11) + 903827712*(q-11)^2 + 181556077*(q-11)^3 + 22728074*(q-11)^4 + 1816680*(q-11)^5 + 90576*(q-11)^6 + 2576*(q-11)^7 + 32*(q-11)^8
private def d_d6_r3_link1_0_0 (q:ℝ):ℝ := q^5*(2*q - 1)^5
theorem d6_r3_link1_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c1 q 6) - lowerV q (r3c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link1_0_0 q*(upperV q (r3c1 q 6) - lowerV q (r3c2 q 6))=n_d6_r3_link1_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link1_0_0,n_d6_r3_link1_0_0]
    ring
  have hn:0<n_d6_r3_link1_0_0 q := by unfold n_d6_r3_link1_0_0; positivity
  have hd:0<d_d6_r3_link1_0_0 q := by unfold d_d6_r3_link1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link1_0_1 (q:ℝ):ℝ := 367424840345 + 318364091083*(q-11) + 122525615487*(q-11)^2 + 27491500825*(q-11)^3 + 3963248414*(q-11)^4 + 380705768*(q-11)^5 + 24367968*(q-11)^6 + 1002192*(q-11)^7 + 24032*(q-11)^8 + 256*(q-11)^9
private def d_d6_r3_link1_0_1 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r3_link1_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c1 q 6) - lowerV q (r3c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link1_0_1 q*(upperS q (r3c1 q 6) - lowerV q (r3c2 q 6))=n_d6_r3_link1_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link1_0_1,n_d6_r3_link1_0_1]
    ring
  have hn:0<n_d6_r3_link1_0_1 q := by unfold n_d6_r3_link1_0_1; positivity
  have hd:0<d_d6_r3_link1_0_1 q := by unfold d_d6_r3_link1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link1_1_0 (q:ℝ):ℝ := 2722789247 + 2283845833*(q-11) + 826129173*(q-11)^2 + 169209115*(q-11)^3 + 21532706*(q-11)^4 + 1746632*(q-11)^5 + 88288*(q-11)^6 + 2544*(q-11)^7 + 32*(q-11)^8
private def d_d6_r3_link1_1_0 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r3_link1_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c1 q 6) - lowerS q (r3c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link1_1_0 q*(upperV q (r3c1 q 6) - lowerS q (r3c2 q 6))=n_d6_r3_link1_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link1_1_0,n_d6_r3_link1_1_0]
    ring
  have hn:0<n_d6_r3_link1_1_0 q := by unfold n_d6_r3_link1_1_0; positivity
  have hd:0<d_d6_r3_link1_1_0 q := by unfold d_d6_r3_link1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link1_1_1 (q:ℝ):ℝ := 8125103614 + 6315932751*(q-11) + 2147106882*(q-11)^2 + 416955866*(q-11)^3 + 50591940*(q-11)^4 + 3927680*(q-11)^5 + 190528*(q-11)^6 + 5280*(q-11)^7 + 64*(q-11)^8
private def d_d6_r3_link1_1_1 (q:ℝ):ℝ := q^4*(2*q - 1)^5
theorem d6_r3_link1_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c1 q 6) - lowerS q (r3c2 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link1_1_1 q*(upperS q (r3c1 q 6) - lowerS q (r3c2 q 6))=n_d6_r3_link1_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link1_1_1,n_d6_r3_link1_1_1]
    ring
  have hn:0<n_d6_r3_link1_1_1 q := by unfold n_d6_r3_link1_1_1; positivity
  have hd:0<d_d6_r3_link1_1_1 q := by unfold d_d6_r3_link1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link2_0_0 (q:ℝ):ℝ := 169754351945 + 148761100603*(q-11) + 57857867643*(q-11)^2 + 13110011017*(q-11)^3 + 1907454170*(q-11)^4 + 184817088*(q-11)^5 + 11925888*(q-11)^6 + 494224*(q-11)^7 + 11936*(q-11)^8 + 128*(q-11)^9
private def d_d6_r3_link2_0_0 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r3_link2_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c2 q 6) - lowerV q (r3c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link2_0_0 q*(upperV q (r3c2 q 6) - lowerV q (r3c3 q 6))=n_d6_r3_link2_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link2_0_0,n_d6_r3_link2_0_0]
    ring
  have hn:0<n_d6_r3_link2_0_0 q := by unfold n_d6_r3_link2_0_0; positivity
  have hd:0<d_d6_r3_link2_0_0 q := by unfold d_d6_r3_link2_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link2_0_1 (q:ℝ):ℝ := 24741053207 + 19199099910*(q-11) + 6515381265*(q-11)^2 + 1262992384*(q-11)^3 + 152966100*(q-11)^4 + 11853088*(q-11)^5 + 573872*(q-11)^6 + 15872*(q-11)^7 + 192*(q-11)^8
private def d_d6_r3_link2_0_1 (q:ℝ):ℝ := 2*q^4*(2*q - 1)^5
theorem d6_r3_link2_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c2 q 6) - lowerV q (r3c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link2_0_1 q*(upperS q (r3c2 q 6) - lowerV q (r3c3 q 6))=n_d6_r3_link2_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link2_0_1,n_d6_r3_link2_0_1]
    ring
  have hn:0<n_d6_r3_link2_0_1 q := by unfold n_d6_r3_link2_0_1; positivity
  have hd:0<d_d6_r3_link2_0_1 q := by unfold d_d6_r3_link2_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link2_1_0 (q:ℝ):ℝ := 3135936508 + 2552590850*(q-11) + 902596416*(q-11)^2 + 181481453*(q-11)^3 + 22726378*(q-11)^4 + 1816680*(q-11)^5 + 90576*(q-11)^6 + 2576*(q-11)^7 + 32*(q-11)^8
private def d_d6_r3_link2_1_0 (q:ℝ):ℝ := 2*q^5*(2*q - 1)^5
theorem d6_r3_link2_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c2 q 6) - lowerS q (r3c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link2_1_0 q*(upperV q (r3c2 q 6) - lowerS q (r3c3 q 6))=n_d6_r3_link2_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link2_1_0,n_d6_r3_link2_1_0]
    ring
  have hn:0<n_d6_r3_link2_1_0 q := by unfold n_d6_r3_link2_1_0; positivity
  have hd:0<d_d6_r3_link2_1_0 q := by unfold d_d6_r3_link2_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link2_1_1 (q:ℝ):ℝ := 34620062875 + 26689665696*(q-11) + 8999477013*(q-11)^2 + 1733642714*(q-11)^3 + 208690440*(q-11)^4 + 16075088*(q-11)^5 + 773776*(q-11)^6 + 21280*(q-11)^7 + 256*(q-11)^8
private def d_d6_r3_link2_1_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r3_link2_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c2 q 6) - lowerS q (r3c3 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link2_1_1 q*(upperS q (r3c2 q 6) - lowerS q (r3c3 q 6))=n_d6_r3_link2_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link2_1_1,n_d6_r3_link2_1_1]
    ring
  have hn:0<n_d6_r3_link2_1_1 q := by unfold n_d6_r3_link2_1_1; positivity
  have hd:0<d_d6_r3_link2_1_1 q := by unfold d_d6_r3_link2_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link3_0_0 (q:ℝ):ℝ := 22489838087 + 17267439997*(q-11) + 5794544541*(q-11)^2 + 1110516559*(q-11)^3 + 132981386*(q-11)^4 + 10190632*(q-11)^5 + 488096*(q-11)^6 + 13360*(q-11)^7 + 160*(q-11)^8
private def d_d6_r3_link3_0_0 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r3_link3_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c3 q 6) - lowerV q (r3c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link3_0_0 q*(upperV q (r3c3 q 6) - lowerV q (r3c4 q 6))=n_d6_r3_link3_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link3_0_0,n_d6_r3_link3_0_0]
    ring
  have hn:0<n_d6_r3_link3_0_0 q := by unfold n_d6_r3_link3_0_0; positivity
  have hd:0<d_d6_r3_link3_0_0 q := by unfold d_d6_r3_link3_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link3_0_1 (q:ℝ):ℝ := 2098443113548 + 1996038073454*(q-11) + 854485354626*(q-11)^2 + 216796179725*(q-11)^3 + 36101504428*(q-11)^4 + 4122886064*(q-11)^5 + 327020904*(q-11)^6 + 17789136*(q-11)^7 + 635136*(q-11)^8 + 13440*(q-11)^9 + 128*(q-11)^10
private def d_d6_r3_link3_0_1 (q:ℝ):ℝ := 2*q^5*(2*q - 1)^5
theorem d6_r3_link3_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c3 q 6) - lowerV q (r3c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link3_0_1 q*(upperS q (r3c3 q 6) - lowerV q (r3c4 q 6))=n_d6_r3_link3_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link3_0_1,n_d6_r3_link3_0_1]
    ring
  have hn:0<n_d6_r3_link3_0_1 q := by unfold n_d6_r3_link3_0_1; positivity
  have hd:0<d_d6_r3_link3_0_1 q := by unfold d_d6_r3_link3_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link3_1_0 (q:ℝ):ℝ := 1469845709 + 970395780*(q-11) + 274226667*(q-11)^2 + 43016158*(q-11)^3 + 4046280*(q-11)^4 + 228272*(q-11)^5 + 7152*(q-11)^6 + 96*(q-11)^7
private def d_d6_r3_link3_1_0 (q:ℝ):ℝ := 2*q^4*(2*q - 1)^5
theorem d6_r3_link3_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c3 q 6) - lowerS q (r3c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link3_1_0 q*(upperV q (r3c3 q 6) - lowerS q (r3c4 q 6))=n_d6_r3_link3_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link3_1_0,n_d6_r3_link3_1_0]
    ring
  have hn:0<n_d6_r3_link3_1_0 q := by unfold n_d6_r3_link3_1_0; positivity
  have hd:0<d_d6_r3_link3_1_0 q := by unfold d_d6_r3_link3_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link3_1_1 (q:ℝ):ℝ := 382430272237 + 328787893932*(q-11) + 125669277183*(q-11)^2 + 28027943138*(q-11)^3 + 4019739528*(q-11)^4 + 384450592*(q-11)^5 + 24519728*(q-11)^6 + 1005600*(q-11)^7 + 24064*(q-11)^8 + 256*(q-11)^9
private def d_d6_r3_link3_1_1 (q:ℝ):ℝ := 4*q^4*(2*q - 1)^5
theorem d6_r3_link3_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c3 q 6) - lowerS q (r3c4 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link3_1_1 q*(upperS q (r3c3 q 6) - lowerS q (r3c4 q 6))=n_d6_r3_link3_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link3_1_1,n_d6_r3_link3_1_1]
    ring
  have hn:0<n_d6_r3_link3_1_1 q := by unfold n_d6_r3_link3_1_1; positivity
  have hd:0<d_d6_r3_link3_1_1 q := by unfold d_d6_r3_link3_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link4_0_0 (q:ℝ):ℝ := 3160767644 + 2561620354*(q-11) + 903827712*(q-11)^2 + 181556077*(q-11)^3 + 22728074*(q-11)^4 + 1816680*(q-11)^5 + 90576*(q-11)^6 + 2576*(q-11)^7 + 32*(q-11)^8
private def d_d6_r3_link4_0_0 (q:ℝ):ℝ := q^5*(2*q - 1)^5
theorem d6_r3_link4_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c4 q 6) - lowerV q (r3c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link4_0_0 q*(upperV q (r3c4 q 6) - lowerV q (r3c5 q 6))=n_d6_r3_link4_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link4_0_0,n_d6_r3_link4_0_0]
    ring
  have hn:0<n_d6_r3_link4_0_0 q := by unfold n_d6_r3_link4_0_0; positivity
  have hd:0<d_d6_r3_link4_0_0 q := by unfold d_d6_r3_link4_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link4_0_1 (q:ℝ):ℝ := 367424840345 + 318364091083*(q-11) + 122525615487*(q-11)^2 + 27491500825*(q-11)^3 + 3963248414*(q-11)^4 + 380705768*(q-11)^5 + 24367968*(q-11)^6 + 1002192*(q-11)^7 + 24032*(q-11)^8 + 256*(q-11)^9
private def d_d6_r3_link4_0_1 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r3_link4_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c4 q 6) - lowerV q (r3c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link4_0_1 q*(upperS q (r3c4 q 6) - lowerV q (r3c5 q 6))=n_d6_r3_link4_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link4_0_1,n_d6_r3_link4_0_1]
    ring
  have hn:0<n_d6_r3_link4_0_1 q := by unfold n_d6_r3_link4_0_1; positivity
  have hd:0<d_d6_r3_link4_0_1 q := by unfold d_d6_r3_link4_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link4_1_0 (q:ℝ):ℝ := 2722789247 + 2283845833*(q-11) + 826129173*(q-11)^2 + 169209115*(q-11)^3 + 21532706*(q-11)^4 + 1746632*(q-11)^5 + 88288*(q-11)^6 + 2544*(q-11)^7 + 32*(q-11)^8
private def d_d6_r3_link4_1_0 (q:ℝ):ℝ := 4*q^5*(2*q - 1)^5
theorem d6_r3_link4_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c4 q 6) - lowerS q (r3c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link4_1_0 q*(upperV q (r3c4 q 6) - lowerS q (r3c5 q 6))=n_d6_r3_link4_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link4_1_0,n_d6_r3_link4_1_0]
    ring
  have hn:0<n_d6_r3_link4_1_0 q := by unfold n_d6_r3_link4_1_0; positivity
  have hd:0<d_d6_r3_link4_1_0 q := by unfold d_d6_r3_link4_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link4_1_1 (q:ℝ):ℝ := 8125103614 + 6315932751*(q-11) + 2147106882*(q-11)^2 + 416955866*(q-11)^3 + 50591940*(q-11)^4 + 3927680*(q-11)^5 + 190528*(q-11)^6 + 5280*(q-11)^7 + 64*(q-11)^8
private def d_d6_r3_link4_1_1 (q:ℝ):ℝ := q^4*(2*q - 1)^5
theorem d6_r3_link4_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c4 q 6) - lowerS q (r3c5 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link4_1_1 q*(upperS q (r3c4 q 6) - lowerS q (r3c5 q 6))=n_d6_r3_link4_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link4_1_1,n_d6_r3_link4_1_1]
    ring
  have hn:0<n_d6_r3_link4_1_1 q := by unfold n_d6_r3_link4_1_1; positivity
  have hd:0<d_d6_r3_link4_1_1 q := by unfold d_d6_r3_link4_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link5_0_0 (q:ℝ):ℝ := 53419684078 + 41505016490*(q-11) + 14085564426*(q-11)^2 + 2729050637*(q-11)^3 + 330340546*(q-11)^4 + 25591528*(q-11)^5 + 1239472*(q-11)^6 + 34320*(q-11)^7 + 416*(q-11)^8
private def d_d6_r3_link5_0_0 (q:ℝ):ℝ := 13*q^5*(2*q - 1)^5
theorem d6_r3_link5_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c5 q 6) - lowerV q (r3c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link5_0_0 q*(upperV q (r3c5 q 6) - lowerV q (r3c6 q 6))=n_d6_r3_link5_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link5_0_0,n_d6_r3_link5_0_0]
    ring
  have hn:0<n_d6_r3_link5_0_0 q := by unfold n_d6_r3_link5_0_0; positivity
  have hd:0<d_d6_r3_link5_0_0 q := by unfold d_d6_r3_link5_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link5_0_1 (q:ℝ):ℝ := 5082813378229 + 4366335715763*(q-11) + 1666765617795*(q-11)^2 + 371101794041*(q-11)^3 + 53110564558*(q-11)^4 + 5066845736*(q-11)^5 + 322229024*(q-11)^6 + 13172432*(q-11)^7 + 314080*(q-11)^8 + 3328*(q-11)^9
private def d_d6_r3_link5_0_1 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r3_link5_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c5 q 6) - lowerV q (r3c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link5_0_1 q*(upperS q (r3c5 q 6) - lowerV q (r3c6 q 6))=n_d6_r3_link5_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link5_0_1,n_d6_r3_link5_0_1]
    ring
  have hn:0<n_d6_r3_link5_0_1 q := by unfold n_d6_r3_link5_0_1; positivity
  have hd:0<d_d6_r3_link5_0_1 q := by unfold d_d6_r3_link5_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link5_1_0 (q:ℝ):ℝ := 4967176142515 + 4277396831729*(q-11) + 1636854940089*(q-11)^2 + 365356743275*(q-11)^3 + 52421245018*(q-11)^4 + 5013938648*(q-11)^5 + 319692256*(q-11)^6 + 13102960*(q-11)^7 + 313248*(q-11)^8 + 3328*(q-11)^9
private def d_d6_r3_link5_1_0 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r3_link5_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c5 q 6) - lowerS q (r3c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link5_1_0 q*(upperV q (r3c5 q 6) - lowerS q (r3c6 q 6))=n_d6_r3_link5_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link5_1_0,n_d6_r3_link5_1_0]
    ring
  have hn:0<n_d6_r3_link5_1_0 q := by unfold n_d6_r3_link5_1_0; positivity
  have hd:0<d_d6_r3_link5_1_0 q := by unfold d_d6_r3_link5_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link5_1_1 (q:ℝ):ℝ := 223552517828 + 172352327505*(q-11) + 58133386140*(q-11)^2 + 11204745232*(q-11)^3 + 1349806056*(q-11)^4 + 104072592*(q-11)^5 + 5015296*(q-11)^6 + 138112*(q-11)^7 + 1664*(q-11)^8
private def d_d6_r3_link5_1_1 (q:ℝ):ℝ := 13*q^4*(2*q - 1)^5
theorem d6_r3_link5_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c5 q 6) - lowerS q (r3c6 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link5_1_1 q*(upperS q (r3c5 q 6) - lowerS q (r3c6 q 6))=n_d6_r3_link5_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link5_1_1,n_d6_r3_link5_1_1]
    ring
  have hn:0<n_d6_r3_link5_1_1 q := by unfold n_d6_r3_link5_1_1; positivity
  have hd:0<d_d6_r3_link5_1_1 q := by unfold d_d6_r3_link5_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link6_0_0 (q:ℝ):ℝ := 146882479605 + 116624670711*(q-11) + 40264612827*(q-11)^2 + 7907761389*(q-11)^3 + 967474350*(q-11)^4 + 75579512*(q-11)^5 + 3684512*(q-11)^6 + 102544*(q-11)^7 + 1248*(q-11)^8
private def d_d6_r3_link6_0_0 (q:ℝ):ℝ := 52*q^5*(2*q - 1)^5
theorem d6_r3_link6_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c6 q 6) - lowerV q (r3c7 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link6_0_0 q*(upperV q (r3c6 q 6) - lowerV q (r3c7 q 6))=n_d6_r3_link6_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link6_0_0,n_d6_r3_link6_0_0]
    ring
  have hn:0<n_d6_r3_link6_0_0 q := by unfold n_d6_r3_link6_0_0; positivity
  have hd:0<d_d6_r3_link6_0_0 q := by unfold d_d6_r3_link6_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link6_0_1 (q:ℝ):ℝ := 6070729911 + 4086719652*(q-11) + 1170113157*(q-11)^2 + 185063106*(q-11)^3 + 17487864*(q-11)^4 + 988624*(q-11)^5 + 30992*(q-11)^6 + 416*(q-11)^7
private def d_d6_r3_link6_0_1 (q:ℝ):ℝ := 26*q^4*(2*q - 1)^5
theorem d6_r3_link6_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c6 q 6) - lowerV q (r3c7 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link6_0_1 q*(upperS q (r3c6 q 6) - lowerV q (r3c7 q 6))=n_d6_r3_link6_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link6_0_1,n_d6_r3_link6_0_1]
    ring
  have hn:0<n_d6_r3_link6_0_1 q := by unfold n_d6_r3_link6_0_1; positivity
  have hd:0<d_d6_r3_link6_0_1 q := by unfold d_d6_r3_link6_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link6_1_0 (q:ℝ):ℝ := 25864340975904 + 24747680050140*(q-11) + 10655481677196*(q-11)^2 + 2718733650351*(q-11)^3 + 455231593374*(q-11)^4 + 52269339516*(q-11)^5 + 4167799480*(q-11)^6 + 227886672*(q-11)^7 + 8177312*(q-11)^8 + 173888*(q-11)^9 + 1664*(q-11)^10
private def d_d6_r3_link6_1_0 (q:ℝ):ℝ := 26*q^5*(2*q - 1)^5
theorem d6_r3_link6_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c6 q 6) - lowerS q (r3c7 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link6_1_0 q*(upperV q (r3c6 q 6) - lowerS q (r3c7 q 6))=n_d6_r3_link6_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link6_1_0,n_d6_r3_link6_1_0]
    ring
  have hn:0<n_d6_r3_link6_1_0 q := by unfold n_d6_r3_link6_1_0; positivity
  have hd:0<d_d6_r3_link6_1_0 q := by unfold d_d6_r3_link6_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link6_1_1 (q:ℝ):ℝ := 4701395957295 + 4070853524040*(q-11) + 1566705558753*(q-11)^2 + 351751417746*(q-11)^3 + 50772650352*(q-11)^4 + 4886106784*(q-11)^5 + 313496976*(q-11)^6 + 12931360*(q-11)^7 + 311168*(q-11)^8 + 3328*(q-11)^9
private def d_d6_r3_link6_1_1 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r3_link6_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c6 q 6) - lowerS q (r3c7 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link6_1_1 q*(upperS q (r3c6 q 6) - lowerS q (r3c7 q 6))=n_d6_r3_link6_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link6_1_1,n_d6_r3_link6_1_1]
    ring
  have hn:0<n_d6_r3_link6_1_1 q := by unfold n_d6_r3_link6_1_1; positivity
  have hd:0<d_d6_r3_link6_1_1 q := by unfold d_d6_r3_link6_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link7_0_0 (q:ℝ):ℝ := 216072875055 + 167615186496*(q-11) + 56837201301*(q-11)^2 + 11006412054*(q-11)^3 + 1331507328*(q-11)^4 + 103056304*(q-11)^5 + 4983888*(q-11)^6 + 137696*(q-11)^7 + 1664*(q-11)^8
private def d_d6_r3_link7_0_0 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r3_link7_0_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c7 q 6) - lowerV q (r3c8 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link7_0_0 q*(upperV q (r3c7 q 6) - lowerV q (r3c8 q 6))=n_d6_r3_link7_0_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link7_0_0,n_d6_r3_link7_0_0]
    ring
  have hn:0<n_d6_r3_link7_0_0 q := by unfold n_d6_r3_link7_0_0; positivity
  have hd:0<d_d6_r3_link7_0_0 q := by unfold d_d6_r3_link7_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link7_0_1 (q:ℝ):ℝ := 12135880101 + 8066578581*(q-11) + 2295577728*(q-11)^2 + 362652684*(q-11)^3 + 34354320*(q-11)^4 + 1951664*(q-11)^5 + 61568*(q-11)^6 + 832*(q-11)^7
private def d_d6_r3_link7_0_1 (q:ℝ):ℝ := 26*q^3*(2*q - 1)^5
theorem d6_r3_link7_0_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c7 q 6) - lowerV q (r3c8 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link7_0_1 q*(upperS q (r3c7 q 6) - lowerV q (r3c8 q 6))=n_d6_r3_link7_0_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link7_0_1,n_d6_r3_link7_0_1]
    ring
  have hn:0<n_d6_r3_link7_0_1 q := by unfold n_d6_r3_link7_0_1; positivity
  have hd:0<d_d6_r3_link7_0_1 q := by unfold d_d6_r3_link7_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link7_1_0 (q:ℝ):ℝ := 52504544343288 + 50146257016158*(q-11) + 21553853473305*(q-11)^2 + 5490365042436*(q-11)^3 + 917870759229*(q-11)^4 + 105230237034*(q-11)^5 + 8378634472*(q-11)^6 + 457494544*(q-11)^7 + 16394768*(q-11)^8 + 348192*(q-11)^9 + 3328*(q-11)^10
private def d_d6_r3_link7_1_0 (q:ℝ):ℝ := 52*q^4*(2*q - 1)^5
theorem d6_r3_link7_1_0 {q:ℝ} (hq:11≤q) : 0 < upperV q (r3c7 q 6) - lowerS q (r3c8 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link7_1_0 q*(upperV q (r3c7 q 6) - lowerS q (r3c8 q 6))=n_d6_r3_link7_1_0 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link7_1_0,n_d6_r3_link7_1_0]
    ring
  have hn:0<n_d6_r3_link7_1_0 q := by unfold n_d6_r3_link7_1_0; positivity
  have hd:0<d_d6_r3_link7_1_0 q := by unfold d_d6_r3_link7_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def n_d6_r3_link7_1_1 (q:ℝ):ℝ := 4777769166405 + 4127509922931*(q-11) + 1585103837841*(q-11)^2 + 355165846095*(q-11)^3 + 51168591474*(q-11)^4 + 4915475864*(q-11)^5 + 314857504*(q-11)^6 + 12967344*(q-11)^7 + 311584*(q-11)^8 + 3328*(q-11)^9
private def d_d6_r3_link7_1_1 (q:ℝ):ℝ := 52*q^3*(2*q - 1)^5
theorem d6_r3_link7_1_1 {q:ℝ} (hq:11≤q) : 0 < upperS q (r3c7 q 6) - lowerS q (r3c8 q 6) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hshift:0≤q-11 := by linarith
  have he:d_d6_r3_link7_1_1 q*(upperS q (r3c7 q 6) - lowerS q (r3c8 q 6))=n_d6_r3_link7_1_1 q := by
    dsimp only [lowerV,lowerS,upperV,upperS,PronicCentralCells.P,Phi,evolve,traceStep,baseP,basePhi,etaP,etaPhi,depthScale,PronicOuterThresholds.tau0,PronicOuterThresholds.sigma0,r3c0,r3c1,r3c2,r3c3,r3c4,r3c5,r3c6,r3c7,r3c8,List.foldl_cons,List.foldl_nil]
    norm_num only [Nat.cast_ofNat,zero_add,pow_zero,pow_one]
    field_simp [hq0.ne',ha0.ne',htwo.ne']
    dsimp only [d_d6_r3_link7_1_1,n_d6_r3_link7_1_1]
    ring
  have hn:0<n_d6_r3_link7_1_1 q := by unfold n_d6_r3_link7_1_1; positivity
  have hd:0<d_d6_r3_link7_1_1 q := by unfold d_d6_r3_link7_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.CentralGuards
#print axioms ArithmeticTopology.CentralGuards.d6_r3_start_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_start_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_finish_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_finish_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_first_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_first_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_first_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_first_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_last_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_last_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_last_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_last_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link0_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link0_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link0_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link0_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link1_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link1_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link1_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link1_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link2_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link2_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link2_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link2_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link3_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link3_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link3_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link3_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link4_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link4_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link4_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link4_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link5_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link5_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link5_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link5_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link6_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link6_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link6_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link6_1_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link7_0_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link7_0_1
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link7_1_0
#print axioms ArithmeticTopology.CentralGuards.d6_r3_link7_1_1
