import ArithmeticTopology.RealAccumulation
import ArithmeticTopology.HeightTwoDoubleZeroExclusion

noncomputable section
namespace ArithmeticTopology.DoubleZeroEquations
open RealAccumulation

/-- A genuine complex double zero at a real point gives both real weighted equations. -/
theorem hasSums {h : ℤ} (hh : 0≤h) {d : ℕ→ℤ} (hd : ∀n, |d n|≤h)
    {r : ℝ} (hr : |r|<1)
    (hz : RootSeries.integerDigitFunction d (r:ℂ)=0)
    (hf : HasDerivAt (RootSeries.integerDigitFunction d) 0 (r:ℂ)) :
    HasSum (fun n:ℕ=>(d n:ℝ)*r^(n+1)) 1 ∧
      HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*r^(n+1)) 0 := by
  have hdR : ∀n, |(d n:ℝ)|≤(h:ℝ) := by intro n; exact_mod_cast hd n
  have hdif := (Continuation.hasDerivAt_complex_digit_series
    (by simpa using hr : ‖(r:ℂ)‖<1) hdR).const_sub 1
  have hsum : (∑' n:ℕ, (d n:ℂ)*(n+1:ℂ)*(r:ℂ)^n)=0 := by
    have he : -(∑' n:ℕ, (d n:ℂ)*(n+1:ℂ)*(r:ℂ)^n)=0 := by
      apply HasDerivAt.unique _ hf
      simpa only [RootSeries.integerDigitFunction,Complex.ofReal_intCast] using hdif
    exact neg_eq_zero.mp he
  apply real_zero_secant_hasSum hh hd hr hz
  unfold secantSeries
  convert hsum using 1
  apply tsum_congr
  intro n
  rw [powerSecant_ofReal]
  ring

/-- The checked21-cell family excludes every actual double zero on the reciprocal gap. -/
theorem height_two_gap {r : ℝ} (hl : (20:ℝ)/39≤|r|) (hr : |r|≤1359/2500)
    {d : ℕ→ℤ} (hd : ∀n, |d n|≤2)
    (hz : RootSeries.integerDigitFunction d (r:ℂ)=0)
    (hf : HasDerivAt (RootSeries.integerDigitFunction d) 0 (r:ℂ)) : False := by
  have hr0 : 0 < |r| := by linarith
  have hr1 : |r|<1 := by linarith
  obtain ⟨hv,hw⟩ := hasSums (by norm_num : (0:ℤ)≤2) hd hr1 hz hf
  apply HeightTwoDoubleZeroExclusion.no_signed_double_zero (x:=r⁻¹) ?_ ?_ hd
    (by simpa using hv) (by simpa using hw)
  · rw [abs_inv]
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hr0).mpr
    nlinarith
  · rw [abs_inv]
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hr0).mpr
    nlinarith
end ArithmeticTopology.DoubleZeroEquations
#print axioms ArithmeticTopology.DoubleZeroEquations.hasSums
#print axioms ArithmeticTopology.DoubleZeroEquations.height_two_gap
