import ArithmeticTopology.PronicFixedCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.FixedSeamGuards
open PronicFixedCells

private def numerator_R1_R0_0_0 (q:ℝ) : ℝ := 2230185 + 1882485*(q-8) + 656640*(q-8)^2 + 121502*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_R1_R0_0_0 (q:ℝ) : ℝ := 13824000 + 12441600*(q-8) + 4798080*(q-8)^2 + 1027808*(q-8)^3 + 132079*(q-8)^4 + 10182*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
theorem R1_R0_0_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_0_0 q*(upperV q (R1 q) - lowerV q (R1 q))=numerator_R1_R0_0_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_0_0,numerator_R1_R0_0_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_0_0 q := by unfold numerator_R1_R0_0_0; positivity
  have hd:0<denominator_R1_R0_0_0 q := by unfold denominator_R1_R0_0_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_0_1 (q:ℝ) : ℝ := 81611490 + 75553740*(q-8) + 29919150*(q-8)^2 + 6572212*(q-8)^3 + 865121*(q-8)^4 + 68250*(q-8)^5 + 2988*(q-8)^6 + 56*(q-8)^7
private def denominator_R1_R0_0_1 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_0_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_0_1 q*(upperS q (R1 q) - lowerV q (R1 q))=numerator_R1_R0_0_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_0_1,numerator_R1_R0_0_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_0_1 q := by unfold numerator_R1_R0_0_1; positivity
  have hd:0<denominator_R1_R0_0_1 q := by unfold denominator_R1_R0_0_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_0_2 (q:ℝ) : ℝ := 3929137 + 3206742*(q-8) + 1086114*(q-8)^2 + 195685*(q-8)^3 + 19802*(q-8)^4 + 1068*(q-8)^5 + 24*(q-8)^6
private def denominator_R1_R0_0_2 (q:ℝ) : ℝ := 13824000 + 12441600*(q-8) + 4798080*(q-8)^2 + 1027808*(q-8)^3 + 132079*(q-8)^4 + 10182*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
theorem R1_R0_0_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R0 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_0_2 q*(upperV q (R0 q) - lowerV q (R1 q))=numerator_R1_R0_0_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_0_2,numerator_R1_R0_0_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_0_2 q := by unfold numerator_R1_R0_0_2; positivity
  have hd:0<denominator_R1_R0_0_2 q := by unfold denominator_R1_R0_0_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_0_3 (q:ℝ) : ℝ := 88407298 + 80850768*(q-8) + 31637046*(q-8)^2 + 6868944*(q-8)^3 + 893913*(q-8)^4 + 69738*(q-8)^5 + 3020*(q-8)^6 + 56*(q-8)^7
private def denominator_R1_R0_0_3 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_0_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R0 q) - lowerV q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_0_3 q*(upperS q (R0 q) - lowerV q (R1 q))=numerator_R1_R0_0_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_0_3,numerator_R1_R0_0_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_0_3 q := by unfold numerator_R1_R0_0_3; positivity
  have hd:0<denominator_R1_R0_0_3 q := by unfold denominator_R1_R0_0_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_1_0 (q:ℝ) : ℝ := 12491490 + 11617740*(q-8) + 4589550*(q-8)^2 + 1000812*(q-8)^3 + 130295*(q-8)^4 + 10134*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
private def denominator_R1_R0_1_0 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_1_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_1_0 q*(upperV q (R1 q) - lowerS q (R1 q))=numerator_R1_R0_1_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_1_0,numerator_R1_R0_1_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_1_0 q := by unfold numerator_R1_R0_1_0; positivity
  have hd:0<denominator_R1_R0_1_0 q := by unfold denominator_R1_R0_1_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_1_1 (q:ℝ) : ℝ := 2661945 + 2156055*(q-8) + 726810*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_R1_R0_1_1 (q:ℝ) : ℝ := 1728000 + 1339200*(q-8) + 432360*(q-8)^2 + 74431*(q-8)^3 + 7206*(q-8)^4 + 372*(q-8)^5 + 8*(q-8)^6
theorem R1_R0_1_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_1_1 q*(upperS q (R1 q) - lowerS q (R1 q))=numerator_R1_R0_1_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_1_1,numerator_R1_R0_1_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_1_1 q := by unfold numerator_R1_R0_1_1; positivity
  have hd:0<denominator_R1_R0_1_1 q := by unfold denominator_R1_R0_1_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_1_2 (q:ℝ) : ℝ := 19287298 + 16914768*(q-8) + 6307446*(q-8)^2 + 1297544*(q-8)^3 + 159087*(q-8)^4 + 11622*(q-8)^5 + 468*(q-8)^6 + 8*(q-8)^7
private def denominator_R1_R0_1_2 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_1_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R0 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_1_2 q*(upperV q (R0 q) - lowerS q (R1 q))=numerator_R1_R0_1_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_1_2,numerator_R1_R0_1_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_1_2 q := by unfold numerator_R1_R0_1_2; positivity
  have hd:0<denominator_R1_R0_1_2 q := by unfold denominator_R1_R0_1_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_1_3 (q:ℝ) : ℝ := 2874314 + 2295041*(q-8) + 763121*(q-8)^2 + 135352*(q-8)^3 + 13512*(q-8)^4 + 720*(q-8)^5 + 16*(q-8)^6
private def denominator_R1_R0_1_3 (q:ℝ) : ℝ := 1728000 + 1339200*(q-8) + 432360*(q-8)^2 + 74431*(q-8)^3 + 7206*(q-8)^4 + 372*(q-8)^5 + 8*(q-8)^6
theorem R1_R0_1_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R0 q) - lowerS q (R1 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_1_3 q*(upperS q (R0 q) - lowerS q (R1 q))=numerator_R1_R0_1_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_1_3,numerator_R1_R0_1_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_1_3 q := by unfold numerator_R1_R0_1_3; positivity
  have hd:0<denominator_R1_R0_1_3 q := by unfold denominator_R1_R0_1_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_2_0 (q:ℝ) : ℝ := 527137 + 556692*(q-8) + 226974*(q-8)^2 + 47311*(q-8)^3 + 5406*(q-8)^4 + 324*(q-8)^5 + 8*(q-8)^6
private def denominator_R1_R0_2_0 (q:ℝ) : ℝ := 13824000 + 12441600*(q-8) + 4798080*(q-8)^2 + 1027808*(q-8)^3 + 132079*(q-8)^4 + 10182*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
theorem R1_R0_2_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerV q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_2_0 q*(upperV q (R1 q) - lowerV q (R0 q))=numerator_R1_R0_2_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_2_0,numerator_R1_R0_2_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_2_0 q := by unfold numerator_R1_R0_2_0; positivity
  have hd:0<denominator_R1_R0_2_0 q := by unfold denominator_R1_R0_2_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_2_1 (q:ℝ) : ℝ := 74799298 + 70250568*(q-8) + 28200486*(q-8)^2 + 6275448*(q-8)^3 + 836329*(q-8)^4 + 66762*(q-8)^5 + 2956*(q-8)^6 + 56*(q-8)^7
private def denominator_R1_R0_2_1 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_2_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerV q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_2_1 q*(upperS q (R1 q) - lowerV q (R0 q))=numerator_R1_R0_2_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_2_1,numerator_R1_R0_2_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_2_1 q := by unfold numerator_R1_R0_2_1; positivity
  have hd:0<denominator_R1_R0_2_1 q := by unfold denominator_R1_R0_2_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_2_2 (q:ℝ) : ℝ := 2226089 + 1880949*(q-8) + 656448*(q-8)^2 + 121494*(q-8)^3 + 12604*(q-8)^4 + 696*(q-8)^5 + 16*(q-8)^6
private def denominator_R1_R0_2_2 (q:ℝ) : ℝ := 13824000 + 12441600*(q-8) + 4798080*(q-8)^2 + 1027808*(q-8)^3 + 132079*(q-8)^4 + 10182*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
theorem R1_R0_2_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R0 q) - lowerV q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_2_2 q*(upperV q (R0 q) - lowerV q (R0 q))=numerator_R1_R0_2_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_2_2,numerator_R1_R0_2_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_2_2 q := by unfold numerator_R1_R0_2_2; positivity
  have hd:0<denominator_R1_R0_2_2 q := by unfold denominator_R1_R0_2_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_2_3 (q:ℝ) : ℝ := 81595106 + 75547596*(q-8) + 29918382*(q-8)^2 + 6572180*(q-8)^3 + 865121*(q-8)^4 + 68250*(q-8)^5 + 2988*(q-8)^6 + 56*(q-8)^7
private def denominator_R1_R0_2_3 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_2_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R0 q) - lowerV q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_2_3 q*(upperS q (R0 q) - lowerV q (R0 q))=numerator_R1_R0_2_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_2_3,numerator_R1_R0_2_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_2_3 q := by unfold numerator_R1_R0_2_3; positivity
  have hd:0<denominator_R1_R0_2_3 q := by unfold denominator_R1_R0_2_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_3_0 (q:ℝ) : ℝ := 5679298 + 6314568*(q-8) + 2870886*(q-8)^2 + 704048*(q-8)^3 + 101503*(q-8)^4 + 8646*(q-8)^5 + 404*(q-8)^6 + 8*(q-8)^7
private def denominator_R1_R0_3_0 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_3_0 {q:ℝ} (hq:8≤q) : 0 < upperV q (R1 q) - lowerS q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_3_0 q*(upperV q (R1 q) - lowerS q (R0 q))=numerator_R1_R0_3_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_3_0,numerator_R1_R0_3_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_3_0 q := by unfold numerator_R1_R0_3_0; positivity
  have hd:0<denominator_R1_R0_3_0 q := by unfold denominator_R1_R0_3_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_3_1 (q:ℝ) : ℝ := 306133 + 213851*(q-8) + 59580*(q-8)^2 + 8288*(q-8)^3 + 576*(q-8)^4 + 16*(q-8)^5
private def denominator_R1_R0_3_1 (q:ℝ) : ℝ := 216000 + 140400*(q-8) + 36495*(q-8)^2 + 4742*(q-8)^3 + 308*(q-8)^4 + 8*(q-8)^5
theorem R1_R0_3_1 {q:ℝ} (hq:8≤q) : 0 < upperS q (R1 q) - lowerS q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_3_1 q*(upperS q (R1 q) - lowerS q (R0 q))=numerator_R1_R0_3_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_3_1,numerator_R1_R0_3_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_3_1 q := by unfold numerator_R1_R0_3_1; positivity
  have hd:0<denominator_R1_R0_3_1 q := by unfold denominator_R1_R0_3_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_3_2 (q:ℝ) : ℝ := 12475106 + 11611596*(q-8) + 4588782*(q-8)^2 + 1000780*(q-8)^3 + 130295*(q-8)^4 + 10134*(q-8)^5 + 436*(q-8)^6 + 8*(q-8)^7
private def denominator_R1_R0_3_2 (q:ℝ) : ℝ := 55296000 + 49766400*(q-8) + 19192320*(q-8)^2 + 4111232*(q-8)^3 + 528316*(q-8)^4 + 40728*(q-8)^5 + 1744*(q-8)^6 + 32*(q-8)^7
theorem R1_R0_3_2 {q:ℝ} (hq:8≤q) : 0 < upperV q (R0 q) - lowerS q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_3_2 q*(upperV q (R0 q) - lowerS q (R0 q))=numerator_R1_R0_3_2 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_3_2,numerator_R1_R0_3_2]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_3_2 q := by unfold numerator_R1_R0_3_2; positivity
  have hd:0<denominator_R1_R0_3_2 q := by unfold denominator_R1_R0_3_2; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_R1_R0_3_3 (q:ℝ) : ℝ := 2661433 + 2155927*(q-8) + 726802*(q-8)^2 + 130618*(q-8)^3 + 13204*(q-8)^4 + 712*(q-8)^5 + 16*(q-8)^6
private def denominator_R1_R0_3_3 (q:ℝ) : ℝ := 1728000 + 1339200*(q-8) + 432360*(q-8)^2 + 74431*(q-8)^3 + 7206*(q-8)^4 + 372*(q-8)^5 + 8*(q-8)^6
theorem R1_R0_3_3 {q:ℝ} (hq:8≤q) : 0 < upperS q (R0 q) - lowerS q (R0 q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_R1_R0_3_3 q*(upperS q (R0 q) - lowerS q (R0 q))=numerator_R1_R0_3_3 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_R1_R0_3_3,numerator_R1_R0_3_3]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_R1_R0_3_3 q := by unfold numerator_R1_R0_3_3; positivity
  have hd:0<denominator_R1_R0_3_3 q := by unfold denominator_R1_R0_3_3; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.FixedSeamGuards
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_0_0
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_0_1
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_0_2
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_0_3
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_1_0
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_1_1
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_1_2
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_1_3
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_2_0
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_2_1
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_2_2
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_2_3
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_3_0
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_3_1
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_3_2
#print axioms ArithmeticTopology.FixedSeamGuards.R1_R0_3_3
