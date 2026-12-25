import ArithmeticTopology.PronicFixedCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.FixedSeamGuards
open PronicFixedCells

private def numerator_W1_R1_0_0 (q:ℝ) : ℝ := 2277289 + 1899893*(q-8) + 658784*(q-8)^2 + 121590*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_W1_R1_0_0 (q:ℝ) : ℝ := 1728000 + 1339200*(q-8) + 432360*(q-8)^2 + 74431*(q-8)^3 + 7206*(q-8)^4 + 372*(q-8)^5 + 8*(q-8)^6
theorem W1_R1_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_0_0 q*(upperV q (W1 q) - lowerV q (W1 q))=numerator_W1_R1_0_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_0_0,numerator_W1_R1_0_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_0_0 q := by unfold numerator_W1_R1_0_0; positivity
  have hd:0<denominator_W1_R1_0_0 q := by unfold denominator_W1_R1_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_0_1 (q:ℝ) : ℝ := 3175906 + 2701772*(q-8) + 951146*(q-8)^2 + 177681*(q-8)^3 + 18602*(q-8)^4 + 1036*(q-8)^5 + 24*(q-8)^6
private def denominator_W1_R1_0_1 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W1_R1_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_0_1 q*(upperS q (W1 q) - lowerV q (W1 q))=numerator_W1_R1_0_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_0_1,numerator_W1_R1_0_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_0_1 q := by unfold numerator_W1_R1_0_1; positivity
  have hd:0<denominator_W1_R1_0_1 q := by unfold denominator_W1_R1_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_0_2 (q:ℝ) : ℝ := 28044994 + 26894536*(q-8) + 11012670*(q-8)^2 + 2498148*(q-8)^3 + 339237*(q-8)^4 + 27586*(q-8)^5 + 1244*(q-8)^6 + 24*(q-8)^7
private def denominator_W1_R1_0_2 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem W1_R1_0_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_0_2 q*(upperV q (R1 q) - lowerV q (W1 q))=numerator_W1_R1_0_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_0_2,numerator_W1_R1_0_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_0_2 q := by unfold numerator_W1_R1_0_2; positivity
  have hd:0<denominator_W1_R1_0_2 q := by unfold denominator_W1_R1_0_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_0_3 (q:ℝ) : ℝ := 786998 + 544800*(q-8) + 150763*(q-8)^2 + 20862*(q-8)^3 + 1444*(q-8)^4 + 40*(q-8)^5
private def denominator_W1_R1_0_3 (q:ℝ) : ℝ := 432000 + 280800*(q-8) + 72990*(q-8)^2 + 9484*(q-8)^3 + 616*(q-8)^4 + 16*(q-8)^5
theorem W1_R1_0_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerV q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_0_3 q*(upperS q (R1 q) - lowerV q (W1 q))=numerator_W1_R1_0_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_0_3,numerator_W1_R1_0_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_0_3 q := by unfold numerator_W1_R1_0_3; positivity
  have hd:0<denominator_W1_R1_0_3 q := by unfold denominator_W1_R1_0_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_1_0 (q:ℝ) : ℝ := 91303906 + 84608972*(q-8) + 33574706*(q-8)^2 + 7396047*(q-8)^3 + 976814*(q-8)^4 + 77348*(q-8)^5 + 3400*(q-8)^6 + 64*(q-8)^7
private def denominator_W1_R1_1_0 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W1_R1_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_1_0 q*(upperV q (W1 q) - lowerS q (W1 q))=numerator_W1_R1_1_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_1_0,numerator_W1_R1_1_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_1_0 q := by unfold numerator_W1_R1_1_0; positivity
  have hd:0<denominator_W1_R1_1_0 q := by unfold denominator_W1_R1_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_1_1 (q:ℝ) : ℝ := 2667833 + 2157495*(q-8) + 726898*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_W1_R1_1_1 (q:ℝ) : ℝ := 216000 + 140400*(q-8) + 36495*(q-8)^2 + 4742*(q-8)^3 + 308*(q-8)^4 + 8*(q-8)^5
theorem W1_R1_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_1_1 q*(upperS q (W1 q) - lowerS q (W1 q))=numerator_W1_R1_1_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_1_1,numerator_W1_R1_1_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_1_1 q := by unfold numerator_W1_R1_1_1; positivity
  have hd:0<denominator_W1_R1_1_1 q := by unfold denominator_W1_R1_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_1_2 (q:ℝ) : ℝ := 342801497 + 362582243*(q-8) + 167769315*(q-8)^2 + 44357607*(q-8)^3 + 7330054*(q-8)^4 + 775248*(q-8)^5 + 51248*(q-8)^6 + 1936*(q-8)^7 + 32*(q-8)^8
private def denominator_W1_R1_1_2 (q:ℝ) : ℝ := 27648000 + 24883200*(q-8) + 9596160*(q-8)^2 + 2055616*(q-8)^3 + 264158*(q-8)^4 + 20364*(q-8)^5 + 872*(q-8)^6 + 16*(q-8)^7
theorem W1_R1_1_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_1_2 q*(upperV q (R1 q) - lowerS q (W1 q))=numerator_W1_R1_1_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_1_2,numerator_W1_R1_1_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_1_2 q := by unfold numerator_W1_R1_1_2; positivity
  have hd:0<denominator_W1_R1_1_2 q := by unfold denominator_W1_R1_1_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_1_3 (q:ℝ) : ℝ := 94786718 + 87300196*(q-8) + 34441378*(q-8)^2 + 7545005*(q-8)^3 + 991226*(q-8)^4 + 78092*(q-8)^5 + 3416*(q-8)^6 + 64*(q-8)^7
private def denominator_W1_R1_1_3 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W1_R1_1_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerS q (W1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_1_3 q*(upperS q (R1 q) - lowerS q (W1 q))=numerator_W1_R1_1_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_1_3,numerator_W1_R1_1_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_1_3 q := by unfold numerator_W1_R1_1_3; positivity
  have hd:0<denominator_W1_R1_1_3 q := by unfold denominator_W1_R1_1_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_2_0 (q:ℝ) : ℝ := 53748994 + 50541136*(q-8) + 20294550*(q-8)^2 + 4513876*(q-8)^3 + 600867*(q-8)^4 + 47886*(q-8)^5 + 2116*(q-8)^6 + 40*(q-8)^7
private def denominator_W1_R1_2_0 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem W1_R1_2_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_2_0 q*(upperV q (W1 q) - lowerV q (R1 q))=numerator_W1_R1_2_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_2_0,numerator_W1_R1_2_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_2_0 q := by unfold numerator_W1_R1_2_0; positivity
  have hd:0<denominator_W1_R1_2_0 q := by unfold denominator_W1_R1_2_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_2_1 (q:ℝ) : ℝ := 3141497 + 2712743*(q-8) + 962415*(q-8)^2 + 180227*(q-8)^3 + 18838*(q-8)^4 + 1044*(q-8)^5 + 24*(q-8)^6
private def denominator_W1_R1_2_1 (q:ℝ) : ℝ := 27648000 + 24883200*(q-8) + 9596160*(q-8)^2 + 2055616*(q-8)^3 + 264158*(q-8)^4 + 20364*(q-8)^5 + 872*(q-8)^6 + 16*(q-8)^7
theorem W1_R1_2_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_2_1 q*(upperS q (W1 q) - lowerV q (R1 q))=numerator_W1_R1_2_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_2_1,numerator_W1_R1_2_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_2_1 q := by unfold numerator_W1_R1_2_1; positivity
  have hd:0<denominator_W1_R1_2_1 q := by unfold denominator_W1_R1_2_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_2_2 (q:ℝ) : ℝ := 2230185 + 1882485*(q-8) + 656640*(q-8)^2 + 121502*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_W1_R1_2_2 (q:ℝ) : ℝ := 13824000 + 12441600*(q-8) + 4798080*(q-8)^2 + 1027808*(q-8)^3 + 132079*(q-8)^4 + 10182*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
theorem W1_R1_2_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_2_2 q*(upperV q (R1 q) - lowerV q (R1 q))=numerator_W1_R1_2_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_2_2,numerator_W1_R1_2_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_2_2 q := by unfold numerator_W1_R1_2_2; positivity
  have hd:0<denominator_W1_R1_2_2 q := by unfold denominator_W1_R1_2_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_2_3 (q:ℝ) : ℝ := 81611490 + 75553740*(q-8) + 29919150*(q-8)^2 + 6572212*(q-8)^3 + 865121*(q-8)^4 + 68250*(q-8)^5 + 2988*(q-8)^6 + 56*(q-8)^7
private def denominator_W1_R1_2_3 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem W1_R1_2_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_2_3 q*(upperS q (R1 q) - lowerV q (R1 q))=numerator_W1_R1_2_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_2_3,numerator_W1_R1_2_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_2_3 q := by unfold numerator_W1_R1_2_3; positivity
  have hd:0<denominator_W1_R1_2_3 q := by unfold denominator_W1_R1_2_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_3_0 (q:ℝ) : ℝ := 3582484 + 2966498*(q-8) + 1020284*(q-8)^2 + 186757*(q-8)^3 + 19202*(q-8)^4 + 1052*(q-8)^5 + 24*(q-8)^6
private def denominator_W1_R1_3_0 (q:ℝ) : ℝ := 3456000 + 2678400*(q-8) + 864720*(q-8)^2 + 148862*(q-8)^3 + 14412*(q-8)^4 + 744*(q-8)^5 + 16*(q-8)^6
theorem W1_R1_3_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_3_0 q*(upperV q (W1 q) - lowerS q (R1 q))=numerator_W1_R1_3_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_3_0,numerator_W1_R1_3_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_3_0 q := by unfold numerator_W1_R1_3_0; positivity
  have hd:0<denominator_W1_R1_3_0 q := by unfold denominator_W1_R1_3_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_3_1 (q:ℝ) : ℝ := 1231718 + 1035196*(q-8) + 356578*(q-8)^2 + 64835*(q-8)^3 + 6590*(q-8)^4 + 356*(q-8)^5 + 8*(q-8)^6
private def denominator_W1_R1_3_1 (q:ℝ) : ℝ := 6912000 + 5356800*(q-8) + 1729440*(q-8)^2 + 297724*(q-8)^3 + 28824*(q-8)^4 + 1488*(q-8)^5 + 32*(q-8)^6
theorem W1_R1_3_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_3_1 q*(upperS q (W1 q) - lowerS q (R1 q))=numerator_W1_R1_3_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_3_1,numerator_W1_R1_3_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_3_1 q := by unfold numerator_W1_R1_3_1; positivity
  have hd:0<denominator_W1_R1_3_1 q := by unfold denominator_W1_R1_3_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_3_2 (q:ℝ) : ℝ := 12491490 + 11617740*(q-8) + 4589550*(q-8)^2 + 1000812*(q-8)^3 + 130295*(q-8)^4 + 10134*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
private def denominator_W1_R1_3_2 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem W1_R1_3_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_3_2 q*(upperV q (R1 q) - lowerS q (R1 q))=numerator_W1_R1_3_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_3_2,numerator_W1_R1_3_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_3_2 q := by unfold numerator_W1_R1_3_2; positivity
  have hd:0<denominator_W1_R1_3_2 q := by unfold denominator_W1_R1_3_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_W1_R1_3_3 (q:ℝ) : ℝ := 2661945 + 2156055*(q-8) + 726810*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_W1_R1_3_3 (q:ℝ) : ℝ := 1728000 + 1339200*(q-8) + 432360*(q-8)^2 + 74431*(q-8)^3 + 7206*(q-8)^4 + 372*(q-8)^5 + 8*(q-8)^6
theorem W1_R1_3_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_W1_R1_3_3 q*(upperS q (R1 q) - lowerS q (R1 q))=numerator_W1_R1_3_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_W1_R1_3_3,numerator_W1_R1_3_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_W1_R1_3_3 q := by unfold numerator_W1_R1_3_3; positivity
  have hd:0<denominator_W1_R1_3_3 q := by unfold denominator_W1_R1_3_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_domain_0 (q:ℝ) : ℝ := 143166138 + 138603240*(q-8) + 57443586*(q-8)^2 + 13213394*(q-8)^3 + 1822115*(q-8)^4 + 150654*(q-8)^5 + 6916*(q-8)^6 + 136*(q-8)^7
private def denominator_R1_domain_0 (q:ℝ) : ℝ := 145152000 + 133228800*(q-8) + 52388640*(q-8)^2 + 11440524*(q-8)^3 + 1498476*(q-8)^4 + 117720*(q-8)^5 + 5136*(q-8)^6 + 96*(q-8)^7
theorem R1_domain_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (W1 q) + 2/3 := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_domain_0 q*(upperV q (W1 q) + 2/3)=numerator_R1_domain_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_domain_0,numerator_R1_domain_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_domain_0 q := by unfold numerator_R1_domain_0; positivity
  have hd:0<denominator_R1_domain_0 q := by unfold denominator_R1_domain_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_domain_1 (q:ℝ) : ℝ := 2320986 + 1953588*(q-8) + 679101*(q-8)^2 + 125008*(q-8)^3 + 12872*(q-8)^4 + 704*(q-8)^5 + 16*(q-8)^6
private def denominator_R1_domain_1 (q:ℝ) : ℝ := 18144000 + 14385600*(q-8) + 4750380*(q-8)^2 + 836268*(q-8)^3 + 82776*(q-8)^4 + 4368*(q-8)^5 + 96*(q-8)^6
theorem R1_domain_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (W1 q) + 2/3 := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_domain_1 q*(upperS q (W1 q) + 2/3)=numerator_R1_domain_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_domain_1,numerator_R1_domain_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_domain_1 q := by unfold numerator_R1_domain_1; positivity
  have hd:0<denominator_R1_domain_1 q := by unfold denominator_R1_domain_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_domain_2 (q:ℝ) : ℝ := 203935770 + 214272180*(q-8) + 98090550*(q-8)^2 + 25561540*(q-8)^3 + 4147239*(q-8)^4 + 428852*(q-8)^5 + 27584*(q-8)^6 + 1008*(q-8)^7 + 16*(q-8)^8
private def denominator_R1_domain_2 (q:ℝ) : ℝ := 1161216000 + 1210982400*(q-8) + 552337920*(q-8)^2 + 143912832*(q-8)^3 + 23428332*(q-8)^4 + 2440236*(q-8)^5 + 158808*(q-8)^6 + 5904*(q-8)^7 + 96*(q-8)^8
theorem R1_domain_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) + 2/3 := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_domain_2 q*(upperV q (R1 q) + 2/3)=numerator_R1_domain_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_domain_2,numerator_R1_domain_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_domain_2 q := by unfold numerator_R1_domain_2; positivity
  have hd:0<denominator_R1_domain_2 q := by unfold denominator_R1_domain_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_domain_3 (q:ℝ) : ℝ := 216305190 + 205567380*(q-8) + 83717370*(q-8)^2 + 18941528*(q-8)^3 + 2571641*(q-8)^4 + 209514*(q-8)^5 + 9484*(q-8)^6 + 184*(q-8)^7
private def denominator_R1_domain_3 (q:ℝ) : ℝ := 145152000 + 133228800*(q-8) + 52388640*(q-8)^2 + 11440524*(q-8)^3 + 1498476*(q-8)^4 + 117720*(q-8)^5 + 5136*(q-8)^6 + 96*(q-8)^7
theorem R1_domain_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) + 2/3 := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_domain_3 q*(upperS q (R1 q) + 2/3)=numerator_R1_domain_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_domain_3,numerator_R1_domain_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_domain_3 q := by unfold numerator_R1_domain_3; positivity
  have hd:0<denominator_R1_domain_3 q := by unfold denominator_R1_domain_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.FixedSeamGuards
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_0_0
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_0_1
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_0_2
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_0_3
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_1_0
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_1_1
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_1_2
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_1_3
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_2_0
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_2_1
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_2_2
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_2_3
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_3_0
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_3_1
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_3_2
#print axioms ArithmeticTopology.FixedSeamGuards.W1_R1_3_3
#print axioms ArithmeticTopology.FixedSeamGuards.R1_domain_0
#print axioms ArithmeticTopology.FixedSeamGuards.R1_domain_1
#print axioms ArithmeticTopology.FixedSeamGuards.R1_domain_2
#print axioms ArithmeticTopology.FixedSeamGuards.R1_domain_3
