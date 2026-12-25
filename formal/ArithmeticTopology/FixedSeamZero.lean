import ArithmeticTopology.PronicFixedCells

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithmeticTopology.FixedSeamGuards
open PronicFixedCells

private def numerator_P_zero_0 (q:ℝ) : ℝ := 5962046 + 6097080*(q-8) + 2660162*(q-8)^2 + 642778*(q-8)^3 + 92995*(q-8)^4 + 8062*(q-8)^5 + 388*(q-8)^6 + 8*(q-8)^7
private def denominator_P_zero_0 (q:ℝ) : ℝ := 48384000 + 44409600*(q-8) + 17462880*(q-8)^2 + 3813508*(q-8)^3 + 499492*(q-8)^4 + 39240*(q-8)^5 + 1712*(q-8)^6 + 32*(q-8)^7
theorem P_zero_0 {q:ℝ} (hq:8≤q) : 0 < -lowerV q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_zero_0 q*(-lowerV q (P q))=numerator_P_zero_0 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_zero_0,numerator_P_zero_0]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_zero_0 q := by unfold numerator_P_zero_0; positivity
  have hd:0<denominator_P_zero_0 q := by unfold denominator_P_zero_0; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

private def numerator_P_zero_1 (q:ℝ) : ℝ := 67373662 + 65046196*(q-8) + 26915117*(q-8)^2 + 6187536*(q-8)^3 + 853504*(q-8)^4 + 70640*(q-8)^5 + 3248*(q-8)^6 + 64*(q-8)^7
private def denominator_P_zero_1 (q:ℝ) : ℝ := 6048000 + 4795200*(q-8) + 1583460*(q-8)^2 + 278756*(q-8)^3 + 27592*(q-8)^4 + 1456*(q-8)^5 + 32*(q-8)^6
theorem P_zero_1 {q:ℝ} (hq:8≤q) : 0 < -lowerS q (P q) := by
  have hq0:0<q := by linarith
  have ha0:0<q-1 := by linarith
  have hh0:0<q-1/2 := by linarith
  have htwo:0<2*q-1 := by linarith
  have hD:D4 q = 4/(2*q-1)^3 := by
    unfold D4
    apply (div_eq_div_iff (by positivity : 2*(q-1/2)^3 ≠ 0) (by positivity : (2*q-1)^3 ≠ 0)).mpr
    ring
  have hshift:0≤q-8 := by linarith
  have he:denominator_P_zero_1 q*(-lowerS q (P q))=numerator_P_zero_1 q := by
    dsimp only [lowerV, lowerS, upperV, upperS, WCell, UCell, RCell, W2, W1, R1, R0, P, U1, WTarget, UTarget, W2Target, U1Target, PronicFixedLayerDrift.layerV, PronicFixedLayerDrift.layerS, PronicOuterThresholds.tau0, PronicOuterThresholds.sigma0, PronicOuterThresholds.Wlo, PronicOuterThresholds.Ulo,denominator_P_zero_1,numerator_P_zero_1]
    simp only [hD,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
    field_simp [hq0.ne',ha0.ne',hh0.ne',htwo.ne']
    ring
  have hn:0<numerator_P_zero_1 q := by unfold numerator_P_zero_1; positivity
  have hd:0<denominator_P_zero_1 q := by unfold denominator_P_zero_1; positivity
  exact (mul_pos_iff_of_pos_left hd).mp (he.symm ▸ hn)

end ArithmeticTopology.FixedSeamGuards
#print axioms ArithmeticTopology.FixedSeamGuards.P_zero_0
#print axioms ArithmeticTopology.FixedSeamGuards.P_zero_1
