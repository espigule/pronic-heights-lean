import ArithmeticTopology.HeightTwoPhaseApproximation

noncomputable section
namespace ArithmeticTopology.HeightTwoErrorBudget
open HeightTwoPhaseDynamics HeightTwoPhaseScale HeightTwoPhaseApproximation

theorem scaled_phase_bound {r x : ℝ} (hr : 0<r) (m : ℕ)
    (hphase : phase r x m≤(9/80)*r^3) :
    (r-x)*r^(3*m)≤9/80 := by
  apply (mul_le_mul_right (pow_pos hr 3)).mp
  simpa only [phase,pow_add,mul_assoc] using hphase

theorem parameter_lower {r x : ℝ} (hr0 : 183/100≤r) (hxr : x≤r)
    {m : ℕ} (hm : 1≤m) (hphase : phase r x m≤(9/80)*r^3) : 9/5≤x := by
  have hr : 0<r := by linarith
  have hs := scaled_phase_bound hr m hphase
  have hr3 : 6≤r^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤183/100) hr0 3
    norm_num at h
    linarith
  have hp : r^3≤r^(3*m) := pow_le_pow_right₀ (by linarith : 1≤r) (by omega)
  have heps := mul_le_mul_of_nonneg_left (le_trans hr3 hp) (sub_nonneg.mpr hxr)
  nlinarith

theorem raw_error_bound {r x : ℝ} (hr0 : 183/100≤r) (hr1 : r≤46/25)
    (hxr : x≤r) (m : ℕ) (hphase : phase r x m≤(9/80)*r^3) :
    rawError r x m≤(19+2*(m:ℝ))/r^(3*m) := by
  have hr : 0<r := by linarith
  have hR : 0<r^(3*m) := pow_pos hr _
  have heps : 0≤r-x := sub_nonneg.mpr hxr
  have hs := scaled_phase_bound hr m hphase
  have ht0 : 0≤(r-x)*r^(3*m) := mul_nonneg heps hR.le
  have ht2 := pow_le_pow_left₀ ht0 hs 2
  have hm : 0≤(m:ℝ) := Nat.cast_nonneg m
  have hr3 : r^3≤7 := by
    have h := pow_le_pow_left₀ hr.le hr1 3
    norm_num at h
    linarith
  have hK0 : 0≤1210+30*(m:ℝ)+12*(m:ℝ)*r^3 := by positivity
  have hK1 : 1210+30*(m:ℝ)+12*(m:ℝ)*r^3≤1210+114*(m:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hr3 (show 0≤12*(m:ℝ) by positivity)]
  have hprod := mul_le_mul hK1 ht2 (sq_nonneg _) (by positivity : (0:ℝ)≤1210+114*(m:ℝ))
  apply (le_div_iff₀ hR).mpr
  have hid : rawError r x m*r^(3*m)=
      30*((r-x)*r^(3*m))+(1210+30*(m:ℝ)+12*(m:ℝ)*r^3)*((r-x)*r^(3*m))^2 := by
    dsimp [rawError]
    ring
  rw [hid]
  nlinarith

def numerator (m : ℕ) : ℝ := (166/105)*(505*(19+2*(m:ℝ))+2475)

theorem geometric_budget {m : ℕ} (hm : 9≤m) :
    numerator m < (9/2000)*(9/5:ℝ)^(3*m) := by
  induction m,hm using Nat.le_induction with
  | base => norm_num [numerator]
  | succ m hm ih =>
    have hn : numerator (m+1)≤2*numerator m := by dsimp [numerator]; push_cast; nlinarith
    have hp : (0:ℝ)<(9/5:ℝ)^(3*m) := by positivity
    have he : (9/5:ℝ)^(3*(m+1))=(9/5:ℝ)^(3*m)*(9/5:ℝ)^3 := by rw [Nat.mul_add,pow_add]
    rw [he]
    norm_num only [show (9/5:ℝ)^3=729/125 by norm_num]
    nlinarith

theorem suffix_error_budget {r x : ℝ} (hr0 : 183/100≤r) (hr1 : r≤46/25)
    (hxr : x≤r) {m : ℕ} (hm : 9≤m) (hphase : phase r x m≤(9/80)*r^3) :
    (166/105)*(505*rawError r x m+22000*(r-x))<9/2000 := by
  have hr : 0<r := by linarith
  have hR : 0<r^(3*m) := pow_pos hr _
  have he := raw_error_bound hr0 hr1 hxr m hphase
  have hs := scaled_phase_bound hr m hphase
  have hnum := geometric_budget hm
  have hp : (9/5:ℝ)^(3*m)≤r^(3*m) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hfinal : numerator m < (9/2000)*r^(3*m) := by linarith
  have he' := (le_div_iff₀ hR).mp he
  apply (mul_lt_mul_right hR).mp
  dsimp [numerator] at hfinal
  nlinarith

end ArithmeticTopology.HeightTwoErrorBudget
