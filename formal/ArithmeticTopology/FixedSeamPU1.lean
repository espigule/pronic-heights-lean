import ArithmeticTopology.PronicFixedCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.FixedSeamGuards
open PronicFixedCells

private def numerator_P_U1_0_0 (q:ℝ) : ℝ := 2277289 + 1899893*(q-8) + 658784*(q-8)^2 + 121590*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_P_U1_0_0 (q:ℝ) : ℝ := 1728000 + 1339200*(q-8) + 432360*(q-8)^2 + 74431*(q-8)^3 + 7206*(q-8)^4 + 372*(q-8)^5 + 8*(q-8)^6
theorem P_U1_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (P q) - lowerV q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_0_0 q*(upperV q (P q) - lowerV q (P q))=numerator_P_U1_0_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_0_0,numerator_P_U1_0_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_0_0 q := by unfold numerator_P_U1_0_0; positivity
  have hd:0<denominator_P_U1_0_0 q := by unfold denominator_P_U1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_0_1 (q:ℝ) : ℝ := 9223906 + 7496972*(q-8) + 2534606*(q-8)^2 + 456437*(q-8)^3 + 46194*(q-8)^4 + 2492*(q-8)^5 + 56*(q-8)^6
private def denominator_P_U1_0_1 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem P_U1_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (P q) - lowerV q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_0_1 q*(upperS q (P q) - lowerV q (P q))=numerator_P_U1_0_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_0_1,numerator_P_U1_0_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_0_1 q := by unfold numerator_P_U1_0_1; positivity
  have hd:0<denominator_P_U1_0_1 q := by unfold denominator_P_U1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_0_2 (q:ℝ) : ℝ := 79007202 + 74911052*(q-8) + 30386218*(q-8)^2 + 6836615*(q-8)^3 + 921566*(q-8)^4 + 74436*(q-8)^5 + 3336*(q-8)^6 + 64*(q-8)^7
private def denominator_P_U1_0_2 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem P_U1_0_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (U1 q) - lowerV q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_0_2 q*(upperV q (U1 q) - lowerV q (P q))=numerator_P_U1_0_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_0_2,numerator_P_U1_0_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_0_2 q := by unfold numerator_P_U1_0_2; positivity
  have hd:0<denominator_P_U1_0_2 q := by unfold denominator_P_U1_0_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_0_3 (q:ℝ) : ℝ := 46010601 + 42653701*(q-8) + 16922549*(q-8)^2 + 3725039*(q-8)^3 + 491370*(q-8)^4 + 38844*(q-8)^5 + 1704*(q-8)^6 + 32*(q-8)^7
private def denominator_P_U1_0_3 (q:ℝ) : ℝ := 3456000 + 2678400*(q-8) + 864720*(q-8)^2 + 148862*(q-8)^3 + 14412*(q-8)^4 + 744*(q-8)^5 + 16*(q-8)^6
theorem P_U1_0_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (U1 q) - lowerV q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_0_3 q*(upperS q (U1 q) - lowerV q (P q))=numerator_P_U1_0_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_0_3,numerator_P_U1_0_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_0_3 q := by unfold numerator_P_U1_0_3; positivity
  have hd:0<denominator_P_U1_0_3 q := by unfold denominator_P_U1_0_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_1_0 (q:ℝ) : ℝ := 85255906 + 79813772*(q-8) + 31991246*(q-8)^2 + 7117291*(q-8)^3 + 949222*(q-8)^4 + 75892*(q-8)^5 + 3368*(q-8)^6 + 64*(q-8)^7
private def denominator_P_U1_1_0 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem P_U1_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (P q) - lowerS q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_1_0 q*(upperV q (P q) - lowerS q (P q))=numerator_P_U1_1_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_1_0,numerator_P_U1_1_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_1_0 q := by unfold numerator_P_U1_1_0; positivity
  have hd:0<denominator_P_U1_1_0 q := by unfold denominator_P_U1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_1_1 (q:ℝ) : ℝ := 2667833 + 2157495*(q-8) + 726898*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_P_U1_1_1 (q:ℝ) : ℝ := 216000 + 140400*(q-8) + 36495*(q-8)^2 + 4742*(q-8)^3 + 308*(q-8)^4 + 8*(q-8)^5
theorem P_U1_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (P q) - lowerS q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_1_1 q*(upperS q (P q) - lowerS q (P q))=numerator_P_U1_1_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_1_1,numerator_P_U1_1_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_1_1 q := by unfold numerator_P_U1_1_1; positivity
  have hd:0<denominator_P_U1_1_1 q := by unfold denominator_P_U1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_1_2 (q:ℝ) : ℝ := 9697122 + 7983188*(q-8) + 2735997*(q-8)^2 + 499722*(q-8)^3 + 51308*(q-8)^4 + 2808*(q-8)^5 + 64*(q-8)^6
private def denominator_P_U1_1_2 (q:ℝ) : ℝ := 432000 + 280800*(q-8) + 72990*(q-8)^2 + 9484*(q-8)^3 + 616*(q-8)^4 + 16*(q-8)^5
theorem P_U1_1_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (U1 q) - lowerS q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_1_2 q*(upperV q (U1 q) - lowerS q (P q))=numerator_P_U1_1_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_1_2,numerator_P_U1_1_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_1_2 q := by unfold numerator_P_U1_1_2; positivity
  have hd:0<denominator_P_U1_1_2 q := by unfold denominator_P_U1_1_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_1_3 (q:ℝ) : ℝ := 21020994 + 17062576*(q-8) + 5767329*(q-8)^2 + 1039210*(q-8)^3 + 105292*(q-8)^4 + 5688*(q-8)^5 + 128*(q-8)^6
private def denominator_P_U1_1_3 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem P_U1_1_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (U1 q) - lowerS q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_1_3 q*(upperS q (U1 q) - lowerS q (P q))=numerator_P_U1_1_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_1_3,numerator_P_U1_1_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_1_3 q := by unfold numerator_P_U1_1_3; positivity
  have hd:0<denominator_P_U1_1_3 q := by unfold denominator_P_U1_1_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_2_0 (q:ℝ) : ℝ := 2975202 + 2594252*(q-8) + 929578*(q-8)^2 + 175761*(q-8)^3 + 18538*(q-8)^4 + 1036*(q-8)^5 + 24*(q-8)^6
private def denominator_P_U1_2_0 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem P_U1_2_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (P q) - lowerV q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_2_0 q*(upperV q (P q) - lowerV q (U1 q))=numerator_P_U1_2_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_2_0,numerator_P_U1_2_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_2_0 q := by unfold numerator_P_U1_2_0; positivity
  have hd:0<denominator_P_U1_2_0 q := by unfold denominator_P_U1_2_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_2_1 (q:ℝ) : ℝ := 193122 + 131588*(q-8) + 35367*(q-8)^2 + 4694*(q-8)^3 + 308*(q-8)^4 + 8*(q-8)^5
private def denominator_P_U1_2_1 (q:ℝ) : ℝ := 432000 + 280800*(q-8) + 72990*(q-8)^2 + 9484*(q-8)^3 + 616*(q-8)^4 + 16*(q-8)^5
theorem P_U1_2_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (P q) - lowerV q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_2_1 q*(upperS q (P q) - lowerV q (U1 q))=numerator_P_U1_2_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_2_1,numerator_P_U1_2_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_2_1 q := by unfold numerator_P_U1_2_1; positivity
  have hd:0<denominator_P_U1_2_1 q := by unfold denominator_P_U1_2_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_2_2 (q:ℝ) : ℝ := 2277289 + 1899893*(q-8) + 658784*(q-8)^2 + 121590*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_P_U1_2_2 (q:ℝ) : ℝ := 216000 + 140400*(q-8) + 36495*(q-8)^2 + 4742*(q-8)^3 + 308*(q-8)^4 + 8*(q-8)^5
theorem P_U1_2_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (U1 q) - lowerV q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_2_2 q*(upperV q (U1 q) - lowerV q (U1 q))=numerator_P_U1_2_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_2_2,numerator_P_U1_2_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_2_2 q := by unfold numerator_P_U1_2_2; positivity
  have hd:0<denominator_P_U1_2_2 q := by unfold denominator_P_U1_2_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_2_3 (q:ℝ) : ℝ := 10735906 + 8695772*(q-8) + 2930471*(q-8)^2 + 526126*(q-8)^3 + 53092*(q-8)^4 + 2856*(q-8)^5 + 64*(q-8)^6
private def denominator_P_U1_2_3 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem P_U1_2_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (U1 q) - lowerV q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_2_3 q*(upperS q (U1 q) - lowerV q (U1 q))=numerator_P_U1_2_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_2_3,numerator_P_U1_2_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_2_3 q := by unfold numerator_P_U1_2_3; positivity
  have hd:0<denominator_P_U1_2_3 q := by unfold denominator_P_U1_2_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_3_0 (q:ℝ) : ℝ := 300026601 + 322676101*(q-8) + 151813469*(q-8)^2 + 40812971*(q-8)^3 + 6857522*(q-8)^4 + 737448*(q-8)^5 + 49568*(q-8)^6 + 1904*(q-8)^7 + 32*(q-8)^8
private def denominator_P_U1_3_0 (q:ℝ) : ℝ := 3456000 + 2678400*(q-8) + 864720*(q-8)^2 + 148862*(q-8)^3 + 14412*(q-8)^4 + 744*(q-8)^5 + 16*(q-8)^6
theorem P_U1_3_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (P q) - lowerS q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_3_0 q*(upperV q (P q) - lowerS q (U1 q))=numerator_P_U1_3_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_3_0,numerator_P_U1_3_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_3_0 q := by unfold numerator_P_U1_3_0; positivity
  have hd:0<denominator_P_U1_3_0 q := by unfold denominator_P_U1_3_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_3_1 (q:ℝ) : ℝ := 75020994 + 71278576*(q-8) + 29030979*(q-8)^2 + 6570630*(q-8)^3 + 892524*(q-8)^4 + 72760*(q-8)^5 + 3296*(q-8)^6 + 64*(q-8)^7
private def denominator_P_U1_3_1 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem P_U1_3_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (P q) - lowerS q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_3_1 q*(upperS q (P q) - lowerS q (U1 q))=numerator_P_U1_3_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_3_1,numerator_P_U1_3_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_3_1 q := by unfold numerator_P_U1_3_1; positivity
  have hd:0<denominator_P_U1_3_1 q := by unfold denominator_P_U1_3_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_3_2 (q:ℝ) : ℝ := 83743906 + 78614972*(q-8) + 31595381*(q-8)^2 + 7047602*(q-8)^3 + 942324*(q-8)^4 + 75528*(q-8)^5 + 3360*(q-8)^6 + 64*(q-8)^7
private def denominator_P_U1_3_2 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem P_U1_3_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (U1 q) - lowerS q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_3_2 q*(upperV q (U1 q) - lowerS q (U1 q))=numerator_P_U1_3_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_3_2,numerator_P_U1_3_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_3_2 q := by unfold numerator_P_U1_3_2; positivity
  have hd:0<denominator_P_U1_3_2 q := by unfold denominator_P_U1_3_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_U1_3_3 (q:ℝ) : ℝ := 2667833 + 2157495*(q-8) + 726898*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_P_U1_3_3 (q:ℝ) : ℝ := 27000 + 14175*(q-8) + 2790*(q-8)^2 + 244*(q-8)^3 + 8*(q-8)^4
theorem P_U1_3_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (U1 q) - lowerS q (U1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_U1_3_3 q*(upperS q (U1 q) - lowerS q (U1 q))=numerator_P_U1_3_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_U1_3_3,numerator_P_U1_3_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_U1_3_3 q := by unfold numerator_P_U1_3_3; positivity
  have hd:0<denominator_P_U1_3_3 q := by unfold denominator_P_U1_3_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.FixedSeamGuards
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_0_0
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_0_1
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_0_2
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_0_3
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_1_0
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_1_1
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_1_2
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_1_3
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_2_0
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_2_1
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_2_2
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_2_3
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_3_0
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_3_1
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_3_2
#print axioms ArithmeticTopology.FixedSeamGuards.P_U1_3_3
