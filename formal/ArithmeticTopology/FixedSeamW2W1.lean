import ArithmeticTopology.PronicFixedCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.FixedSeamGuards
open PronicFixedCells

private def numerator_W2_W1_0_0 (q:ℝ) : ℝ := 2277289 + 1899893*(q-8) + 658784*(q-8)^2 + 121590*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_W2_W1_0_0 (q:ℝ) : ℝ := 216000 + 140400*(q-8) + 36495*(q-8)^2 + 4742*(q-8)^3 + 308*(q-8)^4 + 8*(q-8)^5
theorem W2_W1_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W2 q) - lowerV q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_0_0 q*(upperV q (W2 q) - lowerV q (W2 q))=numerator_W2_W1_0_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_0_0,numerator_W2_W1_0_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_0_0 q := by unfold numerator_W2_W1_0_0; positivity
  have hd:0<denominator_W2_W1_0_0 q := by unfold denominator_W2_W1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_0_1 (q:ℝ) : ℝ := 4687906 + 3900572*(q-8) + 1347011*(q-8)^2 + 247370*(q-8)^3 + 25500*(q-8)^4 + 1400*(q-8)^5 + 32*(q-8)^6
private def denominator_W2_W1_0_1 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem W2_W1_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W2 q) - lowerV q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_0_1 q*(upperS q (W2 q) - lowerV q (W2 q))=numerator_W2_W1_0_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_0_1,numerator_W2_W1_0_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_0_1 q := by unfold numerator_W2_W1_0_1; positivity
  have hd:0<denominator_W2_W1_0_1 q := by unfold denominator_W2_W1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_0_2 (q:ℝ) : ℝ := 45311202 + 42208652*(q-8) + 16808998*(q-8)^2 + 3710513*(q-8)^3 + 490438*(q-8)^4 + 38820*(q-8)^5 + 1704*(q-8)^6 + 32*(q-8)^7
private def denominator_W2_W1_0_2 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W2_W1_0_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerV q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_0_2 q*(upperV q (W1 q) - lowerV q (W2 q))=numerator_W2_W1_0_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_0_2,numerator_W2_W1_0_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_0_2 q := by unfold numerator_W2_W1_0_2; positivity
  have hd:0<denominator_W2_W1_0_2 q := by unfold denominator_W2_W1_0_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_0_3 (q:ℝ) : ℝ := 2461122 + 2024288*(q-8) + 692277*(q-8)^2 + 126080*(q-8)^3 + 12904*(q-8)^4 + 704*(q-8)^5 + 16*(q-8)^6
private def denominator_W2_W1_0_3 (q:ℝ) : ℝ := 432000 + 280800*(q-8) + 72990*(q-8)^2 + 9484*(q-8)^3 + 616*(q-8)^4 + 16*(q-8)^5
theorem W2_W1_0_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerV q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_0_3 q*(upperS q (W1 q) - lowerV q (W2 q))=numerator_W2_W1_0_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_0_3,numerator_W2_W1_0_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_0_3 q := by unfold numerator_W2_W1_0_3; positivity
  have hd:0<denominator_W2_W1_0_3 q := by unfold denominator_W2_W1_0_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_1_0 (q:ℝ) : ℝ := 89791906 + 83410172*(q-8) + 33178841*(q-8)^2 + 7326358*(q-8)^3 + 969916*(q-8)^4 + 76984*(q-8)^5 + 3392*(q-8)^6 + 64*(q-8)^7
private def denominator_W2_W1_1_0 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem W2_W1_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W2 q) - lowerS q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_1_0 q*(upperV q (W2 q) - lowerS q (W2 q))=numerator_W2_W1_1_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_1_0,numerator_W2_W1_1_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_1_0 q := by unfold numerator_W2_W1_1_0; positivity
  have hd:0<denominator_W2_W1_1_0 q := by unfold denominator_W2_W1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_1_1 (q:ℝ) : ℝ := 2667833 + 2157495*(q-8) + 726898*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_W2_W1_1_1 (q:ℝ) : ℝ := 27000 + 14175*(q-8) + 2790*(q-8)^2 + 244*(q-8)^3 + 8*(q-8)^4
theorem W2_W1_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W2 q) - lowerS q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_1_1 q*(upperS q (W2 q) - lowerS q (W2 q))=numerator_W2_W1_1_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_1_1,numerator_W2_W1_1_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_1_1 q := by unfold numerator_W2_W1_1_1; positivity
  have hd:0<denominator_W2_W1_1_1 q := by unfold denominator_W2_W1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_1_2 (q:ℝ) : ℝ := 345386601 + 364688101*(q-8) + 168484619*(q-8)^2 + 44487101*(q-8)^3 + 7343218*(q-8)^4 + 775960*(q-8)^5 + 51264*(q-8)^6 + 1936*(q-8)^7 + 32*(q-8)^8
private def denominator_W2_W1_1_2 (q:ℝ) : ℝ := 3456000 + 2678400*(q-8) + 864720*(q-8)^2 + 148862*(q-8)^3 + 14412*(q-8)^4 + 744*(q-8)^5 + 16*(q-8)^6
theorem W2_W1_1_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerS q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_1_2 q*(upperV q (W1 q) - lowerS q (W2 q))=numerator_W2_W1_1_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_1_2,numerator_W2_W1_1_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_1_2 q := by unfold numerator_W2_W1_1_2; positivity
  have hd:0<denominator_W2_W1_1_2 q := by unfold denominator_W2_W1_1_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_1_3 (q:ℝ) : ℝ := 85604994 + 79859176*(q-8) + 31928259*(q-8)^2 + 7092158*(q-8)^3 + 945308*(q-8)^4 + 75608*(q-8)^5 + 3360*(q-8)^6 + 64*(q-8)^7
private def denominator_W2_W1_1_3 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem W2_W1_1_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerS q (W2 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_1_3 q*(upperS q (W1 q) - lowerS q (W2 q))=numerator_W2_W1_1_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_1_3,numerator_W2_W1_1_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_1_3 q := by unfold numerator_W2_W1_1_3; positivity
  have hd:0<denominator_W2_W1_1_3 q := by unfold denominator_W2_W1_1_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_2_0 (q:ℝ) : ℝ := 36671202 + 35296652*(q-8) + 14506798*(q-8)^2 + 3301863*(q-8)^3 + 449666*(q-8)^4 + 36652*(q-8)^5 + 1656*(q-8)^6 + 32*(q-8)^7
private def denominator_W2_W1_2_0 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W2_W1_2_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W2 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_2_0 q*(upperV q (W2 q) - lowerV q (W1 q))=numerator_W2_W1_2_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_2_0,numerator_W2_W1_2_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_2_0 q := by unfold numerator_W2_W1_2_0; positivity
  have hd:0<denominator_W2_W1_2_0 q := by unfold denominator_W2_W1_2_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_2_1 (q:ℝ) : ℝ := 650601 + 641701*(q-8) + 251399*(q-8)^2 + 50909*(q-8)^3 + 5674*(q-8)^4 + 332*(q-8)^5 + 8*(q-8)^6
private def denominator_W2_W1_2_1 (q:ℝ) : ℝ := 3456000 + 2678400*(q-8) + 864720*(q-8)^2 + 148862*(q-8)^3 + 14412*(q-8)^4 + 744*(q-8)^5 + 16*(q-8)^6
theorem W2_W1_2_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W2 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_2_1 q*(upperS q (W2 q) - lowerV q (W1 q))=numerator_W2_W1_2_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_2_1,numerator_W2_W1_2_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_2_1 q := by unfold numerator_W2_W1_2_1; positivity
  have hd:0<denominator_W2_W1_2_1 q := by unfold denominator_W2_W1_2_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_2_2 (q:ℝ) : ℝ := 2277289 + 1899893*(q-8) + 658784*(q-8)^2 + 121590*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_W2_W1_2_2 (q:ℝ) : ℝ := 1728000 + 1339200*(q-8) + 432360*(q-8)^2 + 74431*(q-8)^3 + 7206*(q-8)^4 + 372*(q-8)^5 + 8*(q-8)^6
theorem W2_W1_2_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_2_2 q*(upperV q (W1 q) - lowerV q (W1 q))=numerator_W2_W1_2_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_2_2,numerator_W2_W1_2_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_2_2 q := by unfold numerator_W2_W1_2_2; positivity
  have hd:0<denominator_W2_W1_2_2 q := by unfold denominator_W2_W1_2_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_2_3 (q:ℝ) : ℝ := 3175906 + 2701772*(q-8) + 951146*(q-8)^2 + 177681*(q-8)^3 + 18602*(q-8)^4 + 1036*(q-8)^5 + 24*(q-8)^6
private def denominator_W2_W1_2_3 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W2_W1_2_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_2_3 q*(upperS q (W1 q) - lowerV q (W1 q))=numerator_W2_W1_2_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_2_3,numerator_W2_W1_2_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_2_3 q := by unfold numerator_W2_W1_2_3; positivity
  have hd:0<denominator_W2_W1_2_3 q := by unfold denominator_W2_W1_2_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_3_0 (q:ℝ) : ℝ := 7429122 + 6090488*(q-8) + 2079087*(q-8)^2 + 378336*(q-8)^3 + 38712*(q-8)^4 + 2112*(q-8)^5 + 48*(q-8)^6
private def denominator_W2_W1_3_0 (q:ℝ) : ℝ := 432000 + 280800*(q-8) + 72990*(q-8)^2 + 9484*(q-8)^3 + 616*(q-8)^4 + 16*(q-8)^5
theorem W2_W1_3_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W2 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_3_0 q*(upperV q (W2 q) - lowerS q (W1 q))=numerator_W2_W1_3_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_3_0,numerator_W2_W1_3_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_3_0 q := by unfold numerator_W2_W1_3_0; positivity
  have hd:0<denominator_W2_W1_3_0 q := by unfold denominator_W2_W1_3_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_3_1 (q:ℝ) : ℝ := 10436994 + 8481976*(q-8) + 2870049*(q-8)^2 + 517682*(q-8)^3 + 52508*(q-8)^4 + 2840*(q-8)^5 + 64*(q-8)^6
private def denominator_W2_W1_3_1 (q:ℝ) : ℝ := 864000 + 561600*(q-8) + 145980*(q-8)^2 + 18968*(q-8)^3 + 1232*(q-8)^4 + 32*(q-8)^5
theorem W2_W1_3_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W2 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_3_1 q*(upperS q (W2 q) - lowerS q (W1 q))=numerator_W2_W1_3_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_3_1,numerator_W2_W1_3_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_3_1 q := by unfold numerator_W2_W1_3_1; positivity
  have hd:0<denominator_W2_W1_3_1 q := by unfold denominator_W2_W1_3_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_3_2 (q:ℝ) : ℝ := 91303906 + 84608972*(q-8) + 33574706*(q-8)^2 + 7396047*(q-8)^3 + 976814*(q-8)^4 + 77348*(q-8)^5 + 3400*(q-8)^6 + 64*(q-8)^7
private def denominator_W2_W1_3_2 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W2_W1_3_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_3_2 q*(upperV q (W1 q) - lowerS q (W1 q))=numerator_W2_W1_3_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_3_2,numerator_W2_W1_3_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_3_2 q := by unfold numerator_W2_W1_3_2; positivity
  have hd:0<denominator_W2_W1_3_2 q := by unfold denominator_W2_W1_3_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W2_W1_3_3 (q:ℝ) : ℝ := 2667833 + 2157495*(q-8) + 726898*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_W2_W1_3_3 (q:ℝ) : ℝ := 216000 + 140400*(q-8) + 36495*(q-8)^2 + 4742*(q-8)^3 + 308*(q-8)^4 + 8*(q-8)^5
theorem W2_W1_3_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W2_W1_3_3 q*(upperS q (W1 q) - lowerS q (W1 q))=numerator_W2_W1_3_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W2_W1_3_3,numerator_W2_W1_3_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W2_W1_3_3 q := by unfold numerator_W2_W1_3_3; positivity
  have hd:0<denominator_W2_W1_3_3 q := by unfold denominator_W2_W1_3_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.FixedSeamGuards
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_0_0
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_0_1
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_0_2
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_0_3
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_1_0
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_1_1
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_1_2
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_1_3
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_2_0
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_2_1
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_2_2
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_2_3
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_3_0
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_3_1
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_3_2
#print axioms ArithmeticTopology.FixedSeamGuards.W2_W1_3_3
