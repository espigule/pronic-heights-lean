import ArithmeticTopology.PronicFixedCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.FixedSeamGuards
open PronicFixedCells

private def numerator_W_target_lowerV (q:ℝ) : ℝ := 10118390 + 16398920*(q-8) + 9351525*(q-8)^2 + 2703718*(q-8)^3 + 444990*(q-8)^4 + 42476*(q-8)^5 + 2200*(q-8)^6 + 48*(q-8)^7
private def denominator_W_target_lowerV (q:ℝ) : ℝ := 30240000 + 23976000*(q-8) + 7917300*(q-8)^2 + 1393780*(q-8)^3 + 137960*(q-8)^4 + 7280*(q-8)^5 + 160*(q-8)^6
theorem W_target_lowerV {q:ℝ} (hq:8≤q) : 0 < WTarget q - lowerV q (W2Target q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W_target_lowerV q*(WTarget q - lowerV q (W2Target q))=numerator_W_target_lowerV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W_target_lowerV,numerator_W_target_lowerV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W_target_lowerV q := by unfold numerator_W_target_lowerV; positivity
  have hd:0<denominator_W_target_lowerV q := by unfold denominator_W_target_lowerV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W_target_lowerS (q:ℝ) : ℝ := 354251830 + 339866480*(q-8) + 139695965*(q-8)^2 + 31890776*(q-8)^3 + 4367088*(q-8)^4 + 358736*(q-8)^5 + 16368*(q-8)^6 + 320*(q-8)^7
private def denominator_W_target_lowerS (q:ℝ) : ℝ := 3780000 + 2524500*(q-8) + 674100*(q-8)^2 + 89960*(q-8)^3 + 6000*(q-8)^4 + 160*(q-8)^5
theorem W_target_lowerS {q:ℝ} (hq:8≤q) : 0 < WTarget q - lowerS q (W2Target q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W_target_lowerS q*(WTarget q - lowerS q (W2Target q))=numerator_W_target_lowerS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W_target_lowerS,numerator_W_target_lowerS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W_target_lowerS q := by unfold numerator_W_target_lowerS; positivity
  have hd:0<denominator_W_target_lowerS q := by unfold denominator_W_target_lowerS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W_target_upperV (q:ℝ) : ℝ := 308630390 + 295103720*(q-8) + 120872415*(q-8)^2 + 27494402*(q-8)^3 + 3751370*(q-8)^4 + 307044*(q-8)^5 + 13960*(q-8)^6 + 272*(q-8)^7
private def denominator_W_target_upperV (q:ℝ) : ℝ := 30240000 + 23976000*(q-8) + 7917300*(q-8)^2 + 1393780*(q-8)^3 + 137960*(q-8)^4 + 7280*(q-8)^5 + 160*(q-8)^6
theorem W_target_upperV {q:ℝ} (hq:8≤q) : 0 < upperV q (W2Target q) - WTarget q := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W_target_upperV q*(upperV q (W2Target q) - WTarget q)=numerator_W_target_upperV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W_target_upperV,numerator_W_target_upperV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W_target_upperV q := by unfold numerator_W_target_upperV; positivity
  have hd:0<denominator_W_target_upperV q := by unfold denominator_W_target_upperV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W_target_upperS (q:ℝ) : ℝ := 19235830 + 15537080*(q-8) + 5219495*(q-8)^2 + 933704*(q-8)^3 + 93832*(q-8)^4 + 5024*(q-8)^5 + 112*(q-8)^6
private def denominator_W_target_upperS (q:ℝ) : ℝ := 3780000 + 2524500*(q-8) + 674100*(q-8)^2 + 89960*(q-8)^3 + 6000*(q-8)^4 + 160*(q-8)^5
theorem W_target_upperS {q:ℝ} (hq:8≤q) : 0 < upperS q (W2Target q) - WTarget q := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W_target_upperS q*(upperS q (W2Target q) - WTarget q)=numerator_W_target_upperS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W_target_upperS,numerator_W_target_upperS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W_target_upperS q := by unfold numerator_W_target_upperS; positivity
  have hd:0<denominator_W_target_upperS q := by unfold denominator_W_target_upperS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_U_target_lowerV (q:ℝ) : ℝ := 187149510 + 183803570*(q-8) + 77160355*(q-8)^2 + 17955792*(q-8)^3 + 2502480*(q-8)^4 + 208944*(q-8)^5 + 9680*(q-8)^6 + 192*(q-8)^7
private def denominator_U_target_lowerV (q:ℝ) : ℝ := 30240000 + 23976000*(q-8) + 7917300*(q-8)^2 + 1393780*(q-8)^3 + 137960*(q-8)^4 + 7280*(q-8)^5 + 160*(q-8)^6
theorem U_target_lowerV {q:ℝ} (hq:8≤q) : 0 < UTarget q - lowerV q (U1Target q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_U_target_lowerV q*(UTarget q - lowerV q (U1Target q))=numerator_U_target_lowerV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_U_target_lowerV,numerator_U_target_lowerV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_U_target_lowerV q := by unfold numerator_U_target_lowerV; positivity
  have hd:0<denominator_U_target_lowerV q := by unfold denominator_U_target_lowerV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_U_target_lowerS (q:ℝ) : ℝ := 43740090 + 36604295*(q-8) + 12756830*(q-8)^2 + 2370108*(q-8)^3 + 247608*(q-8)^4 + 13792*(q-8)^5 + 320*(q-8)^6
private def denominator_U_target_lowerS (q:ℝ) : ℝ := 472500 + 256500*(q-8) + 52200*(q-8)^2 + 4720*(q-8)^3 + 160*(q-8)^4
theorem U_target_lowerS {q:ℝ} (hq:8≤q) : 0 < UTarget q - lowerS q (U1Target q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_U_target_lowerS q*(UTarget q - lowerS q (U1Target q))=numerator_U_target_lowerS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_U_target_lowerS,numerator_U_target_lowerS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_U_target_lowerS q := by unfold numerator_U_target_lowerS; positivity
  have hd:0<denominator_U_target_lowerS q := by unfold denominator_U_target_lowerS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_U_target_upperV (q:ℝ) : ℝ := 131097510 + 127430270*(q-8) + 53009665*(q-8)^2 + 12237528*(q-8)^3 + 1693720*(q-8)^4 + 140576*(q-8)^5 + 6480*(q-8)^6 + 128*(q-8)^7
private def denominator_U_target_upperV (q:ℝ) : ℝ := 30240000 + 23976000*(q-8) + 7917300*(q-8)^2 + 1393780*(q-8)^3 + 137960*(q-8)^4 + 7280*(q-8)^5 + 160*(q-8)^6
theorem U_target_upperV {q:ℝ} (hq:8≤q) : 0 < upperV q (U1Target q) - UTarget q := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_U_target_upperV q*(upperV q (U1Target q) - UTarget q)=numerator_U_target_upperV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_U_target_upperV,numerator_U_target_upperV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_U_target_upperV q := by unfold numerator_U_target_upperV; positivity
  have hd:0<denominator_U_target_upperV q := by unfold denominator_U_target_upperV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_U_target_upperS (q:ℝ) : ℝ := 23504220 + 18803350*(q-8) + 6253005*(q-8)^2 + 1106626*(q-8)^3 + 109948*(q-8)^4 + 5816*(q-8)^5 + 128*(q-8)^6
private def denominator_U_target_upperS (q:ℝ) : ℝ := 3780000 + 2524500*(q-8) + 674100*(q-8)^2 + 89960*(q-8)^3 + 6000*(q-8)^4 + 160*(q-8)^5
theorem U_target_upperS {q:ℝ} (hq:8≤q) : 0 < upperS q (U1Target q) - UTarget q := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_U_target_upperS q*(upperS q (U1Target q) - UTarget q)=numerator_U_target_upperS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_U_target_upperS,numerator_U_target_upperS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_U_target_upperS q := by unfold numerator_U_target_upperS; positivity
  have hd:0<denominator_U_target_upperS q := by unfold denominator_U_target_upperS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_half_lowerV (q:ℝ) : ℝ := 58978590 + 57483060*(q-8) + 23904450*(q-8)^2 + 5503260*(q-8)^3 + 758081*(q-8)^4 + 62522*(q-8)^5 + 2860*(q-8)^6 + 56*(q-8)^7
private def denominator_R1_half_lowerV (q:ℝ) : ℝ := 387072000 + 403660800*(q-8) + 184112640*(q-8)^2 + 47970944*(q-8)^3 + 7809444*(q-8)^4 + 813412*(q-8)^5 + 52936*(q-8)^6 + 1968*(q-8)^7 + 32*(q-8)^8
theorem R1_half_lowerV {q:ℝ} (hq:8≤q) : 0 < (-1/2) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_half_lowerV q*((-1/2) - lowerV q (R1 q))=numerator_R1_half_lowerV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_half_lowerV,numerator_R1_half_lowerV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_half_lowerV q := by unfold numerator_R1_half_lowerV; positivity
  have hd:0<denominator_R1_half_lowerV q := by unfold denominator_R1_half_lowerV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_half_lowerS (q:ℝ) : ℝ := 10496730 + 9896460*(q-8) + 3979590*(q-8)^2 + 886286*(q-8)^3 + 118219*(q-8)^4 + 9454*(q-8)^5 + 420*(q-8)^6 + 8*(q-8)^7
private def denominator_R1_half_lowerS (q:ℝ) : ℝ := 48384000 + 44409600*(q-8) + 17462880*(q-8)^2 + 3813508*(q-8)^3 + 499492*(q-8)^4 + 39240*(q-8)^5 + 1712*(q-8)^6 + 32*(q-8)^7
theorem R1_half_lowerS {q:ℝ} (hq:8≤q) : 0 < (-1/2) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_half_lowerS q*((-1/2) - lowerS q (R1 q))=numerator_R1_half_lowerS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_half_lowerS,numerator_R1_half_lowerS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_half_lowerS q := by unfold numerator_R1_half_lowerS; positivity
  have hd:0<denominator_R1_half_lowerS q := by unfold denominator_R1_half_lowerS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_half_upperV (q:ℝ) : ℝ := 3466590 + 4147260*(q-8) + 2011410*(q-8)^2 + 525356*(q-8)^3 + 80839*(q-8)^4 + 7382*(q-8)^5 + 372*(q-8)^6 + 8*(q-8)^7
private def denominator_R1_half_upperV (q:ℝ) : ℝ := 387072000 + 403660800*(q-8) + 184112640*(q-8)^2 + 47970944*(q-8)^3 + 7809444*(q-8)^4 + 813412*(q-8)^5 + 52936*(q-8)^6 + 1968*(q-8)^7 + 32*(q-8)^8
theorem R1_half_upperV {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - (-1/2) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_half_upperV q*(upperV q (R1 q) - (-1/2))=numerator_R1_half_upperV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_half_upperV,numerator_R1_half_upperV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_half_upperV q := by unfold numerator_R1_half_upperV; positivity
  have hd:0<denominator_R1_half_upperV q := by unfold denominator_R1_half_upperV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_half_upperS (q:ℝ) : ℝ := 64037730 + 61120860*(q-8) + 24995310*(q-8)^2 + 5678258*(q-8)^3 + 773965*(q-8)^4 + 63298*(q-8)^5 + 2876*(q-8)^6 + 56*(q-8)^7
private def denominator_R1_half_upperS (q:ℝ) : ℝ := 48384000 + 44409600*(q-8) + 17462880*(q-8)^2 + 3813508*(q-8)^3 + 499492*(q-8)^4 + 39240*(q-8)^5 + 1712*(q-8)^6 + 32*(q-8)^7
theorem R1_half_upperS {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - (-1/2) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_half_upperS q*(upperS q (R1 q) - (-1/2))=numerator_R1_half_upperS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_half_upperS,numerator_R1_half_upperS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_half_upperS q := by unfold numerator_R1_half_upperS; positivity
  have hd:0<denominator_R1_half_upperS q := by unfold denominator_R1_half_upperS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R0_half_lowerV (q:ℝ) : ℝ := 11293246 + 13548664*(q-8) + 6570630*(q-8)^2 + 1707248*(q-8)^3 + 259773*(q-8)^4 + 23314*(q-8)^5 + 1148*(q-8)^6 + 24*(q-8)^7
private def denominator_R0_half_lowerV (q:ℝ) : ℝ := 387072000 + 403660800*(q-8) + 184112640*(q-8)^2 + 47970944*(q-8)^3 + 7809444*(q-8)^4 + 813412*(q-8)^5 + 52936*(q-8)^6 + 1968*(q-8)^7 + 32*(q-8)^8
theorem R0_half_lowerV {q:ℝ} (hq:8≤q) : 0 < (-1/2) - lowerV q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R0_half_lowerV q*((-1/2) - lowerV q (R0 q))=numerator_R0_half_lowerV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R0_half_lowerV,numerator_R0_half_lowerV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R0_half_lowerV q := by unfold numerator_R0_half_lowerV; positivity
  have hd:0<denominator_R0_half_lowerV q := by unfold denominator_R0_half_lowerV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R0_half_lowerS (q:ℝ) : ℝ := 4536062 + 5149744*(q-8) + 2406202*(q-8)^2 + 608458*(q-8)^3 + 90659*(q-8)^4 + 7998*(q-8)^5 + 388*(q-8)^6 + 8*(q-8)^7
private def denominator_R0_half_lowerS (q:ℝ) : ℝ := 48384000 + 44409600*(q-8) + 17462880*(q-8)^2 + 3813508*(q-8)^3 + 499492*(q-8)^4 + 39240*(q-8)^5 + 1712*(q-8)^6 + 32*(q-8)^7
theorem R0_half_lowerS {q:ℝ} (hq:8≤q) : 0 < (-1/2) - lowerS q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R0_half_lowerS q*((-1/2) - lowerS q (R0 q))=numerator_R0_half_lowerS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R0_half_lowerS,numerator_R0_half_lowerS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R0_half_lowerS q := by unfold numerator_R0_half_lowerS; positivity
  have hd:0<denominator_R0_half_lowerS q := by unfold denominator_R0_half_lowerS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R0_half_upperV (q:ℝ) : ℝ := 51037246 + 48022264*(q-8) + 19333710*(q-8)^2 + 4320376*(q-8)^3 + 579115*(q-8)^4 + 46590*(q-8)^5 + 2084*(q-8)^6 + 40*(q-8)^7
private def denominator_R0_half_upperV (q:ℝ) : ℝ := 387072000 + 403660800*(q-8) + 184112640*(q-8)^2 + 47970944*(q-8)^3 + 7809444*(q-8)^4 + 813412*(q-8)^5 + 52936*(q-8)^6 + 1968*(q-8)^7 + 32*(q-8)^8
theorem R0_half_upperV {q:ℝ} (hq:8≤q) : 0 < upperV q (R0 q) - (-1/2) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R0_half_upperV q*(upperV q (R0 q) - (-1/2))=numerator_R0_half_upperV q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R0_half_upperV,numerator_R0_half_upperV]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R0_half_upperV q := by unfold numerator_R0_half_upperV; positivity
  have hd:0<denominator_R0_half_upperV q := by unfold denominator_R0_half_upperV; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R0_half_upperS (q:ℝ) : ℝ := 69984062 + 65861944*(q-8) + 26567962*(q-8)^2 + 5956054*(q-8)^3 + 801525*(q-8)^4 + 64754*(q-8)^5 + 2908*(q-8)^6 + 56*(q-8)^7
private def denominator_R0_half_upperS (q:ℝ) : ℝ := 48384000 + 44409600*(q-8) + 17462880*(q-8)^2 + 3813508*(q-8)^3 + 499492*(q-8)^4 + 39240*(q-8)^5 + 1712*(q-8)^6 + 32*(q-8)^7
theorem R0_half_upperS {q:ℝ} (hq:8≤q) : 0 < upperS q (R0 q) - (-1/2) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R0_half_upperS q*(upperS q (R0 q) - (-1/2))=numerator_R0_half_upperS q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R0_half_upperS,numerator_R0_half_upperS]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R0_half_upperS q := by unfold numerator_R0_half_upperS; positivity
  have hd:0<denominator_R0_half_upperS q := by unfold denominator_R0_half_upperS; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.FixedSeamGuards
#print axioms ArithmeticTopology.FixedSeamGuards.W_target_lowerV
#print axioms ArithmeticTopology.FixedSeamGuards.W_target_lowerS
#print axioms ArithmeticTopology.FixedSeamGuards.W_target_upperV
#print axioms ArithmeticTopology.FixedSeamGuards.W_target_upperS
#print axioms ArithmeticTopology.FixedSeamGuards.U_target_lowerV
#print axioms ArithmeticTopology.FixedSeamGuards.U_target_lowerS
#print axioms ArithmeticTopology.FixedSeamGuards.U_target_upperV
#print axioms ArithmeticTopology.FixedSeamGuards.U_target_upperS
#print axioms ArithmeticTopology.FixedSeamGuards.R1_half_lowerV
#print axioms ArithmeticTopology.FixedSeamGuards.R1_half_lowerS
#print axioms ArithmeticTopology.FixedSeamGuards.R1_half_upperV
#print axioms ArithmeticTopology.FixedSeamGuards.R1_half_upperS
#print axioms ArithmeticTopology.FixedSeamGuards.R0_half_lowerV
#print axioms ArithmeticTopology.FixedSeamGuards.R0_half_lowerS
#print axioms ArithmeticTopology.FixedSeamGuards.R0_half_upperV
#print axioms ArithmeticTopology.FixedSeamGuards.R0_half_upperS
