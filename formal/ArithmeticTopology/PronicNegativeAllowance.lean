import ArithmeticTopology.PronicScaleComparison

/-! The coarse low-height endpoint allowance dominates every later
positive-offset trace error. -/
noncomputable section
namespace ArithmeticTopology.PronicNegativeAllowance

theorem allowance {q eta : ℝ} {m k : ℕ} (hq : 4≤q) (hq7 : q≤7)
    (hm : 11≤m) (hk : k≤2)
    (heta : 10000*(1/(2*(q-1/2)^10))≤eta) :
    (2*(m:ℝ)+7)/(2*(q-1/2)^(m-1))≤eta/((q-1)*q^k) := by
  have hq0 : 0<q := by linarith
  have hden : 0<(q-1)*q^k := mul_pos (by linarith) (pow_pos hq0 _)
  have hpk : q^k≤49 := by
    have hp := pow_le_pow_right₀ (by linarith : 1≤q) hk
    have h2 : q^2≤49 := by nlinarith
    exact hp.trans h2
  have hbound : (q-1)*q^k≤294 := by
    calc
      _ ≤ 6*49 := mul_le_mul (by linarith) hpk (pow_nonneg hq0.le _) (by norm_num)
      _ = _ := by norm_num
  let D : ℝ := 1/(2*(q-1/2)^10)
  have hD : 0≤D := by dsimp [D]; positivity
  have he := PronicScaleComparison.affine_depth_bound (ρ:=q-1/2) (A:=7) (B:=2)
    (by linarith) (by norm_num) (by norm_num) (k:=11) (by omega) hm
  norm_num at he
  have he' : (2*(m:ℝ)+7)/(2*(q-1/2)^(m-1))≤29*D := by
    calc
      _ = (7+2*(m:ℝ))/(2*(q-1/2)^(m-1)) := by ring
      _ ≤ 29/(2*(q-1/2)^10) := he
      _ = _ := by dsimp [D]; ring
  apply (le_div_iff₀ hden).mpr
  have hp := mul_le_mul he' hbound hden.le (mul_nonneg (by norm_num : (0:ℝ)≤29) hD)
  change 10000*D≤eta at heta
  nlinarith only [hp,heta,hD]

end ArithmeticTopology.PronicNegativeAllowance
#print axioms ArithmeticTopology.PronicNegativeAllowance.allowance
