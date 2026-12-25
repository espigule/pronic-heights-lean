import ArithmeticTopology.UniversalDoubleZeroBound

/-! Rational interval bounds used in the height-two first-deviation argument. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoDeviationBounds

def G (r : ℝ) := 1-r-r^2-r^3
def D (r : ℝ) := 1-r^3
def A (r : ℝ) := 2*(1+2*r+3*r^2)/D r-3*r^2*G r/(D r)^2

/-- All scalar estimates use the fixed rational interval, without a numerical
approximation to the Tribonacci root. -/
theorem interval_bounds {r : ℝ} (hl : 1359/2500≤r) (hr : r<6/11)
    (hg : 0<G r) :
    1/2<r ∧ r<1 ∧ G r<1/3750 ∧ 4/5<D r ∧ D r≤1 ∧
    5<A r ∧ A r<15/2 := by
  have r0 : 0≤r := by linarith
  have rhalf : 1/2<r := by linarith
  have r1 : r<1 := by linarith
  have r2l : (1359/2500:ℝ)^2≤r^2 := by gcongr
  have r3l : (1359/2500:ℝ)^3≤r^3 := by gcongr
  have r2u : r^2<(6/11:ℝ)^2 := by gcongr
  have r3u : r^3<(6/11:ℝ)^3 := by gcongr
  have gsmall : G r<1/3750 := by dsimp [G]; nlinarith
  have dlo : 4/5<D r := by dsimp [D]; nlinarith
  have dhi : D r≤1 := by dsimp [D]; linarith [pow_nonneg r0 3]
  have d0 : 0<D r := by linarith
  have k0 : 0<1+2*r+3*r^2 := by positivity
  have kl : 11/4<1+2*r+3*r^2 := by nlinarith [sq_nonneg (r-1/2)]
  have ku : 1+2*r+3*r^2<3 := by nlinarith
  have leading_lo : 11/2<2*(1+2*r+3*r^2)/D r := by
    apply (lt_div_iff₀ d0).2
    nlinarith
  have leading_hi : 2*(1+2*r+3*r^2)/D r<15/2 := by
    apply (div_lt_iff₀ d0).2
    nlinarith
  have loss0 : 0≤3*r^2*G r/(D r)^2 := by positivity
  have loss_small : 3*r^2*G r/(D r)^2<1/2 := by
    apply (div_lt_iff₀ (sq_pos_of_pos d0)).2
    have hh : 3*r^2*G r<3*(6/11:ℝ)^2*(1/3750) := by gcongr
    nlinarith [sq_nonneg (D r-4/5)]
  refine ⟨rhalf,r1,gsmall,dlo,dhi,?_,?_⟩ <;> dsimp [A] <;> linarith

/-- The derivative majorant is strictly smaller than the reference factor. -/
theorem derivative_majorant {r : ℝ} (hl : 1359/2500≤r) (hr : r<6/11)
    (hg : 0<G r) : 1/(1-r)^2<5 := by
  have hb := interval_bounds hl hr hg
  apply (div_lt_iff₀ (sq_pos_of_pos (by linarith : 0<1-r))).2
  nlinarith [sq_nonneg (r-6/11)]

/-- Once the reference multiplier is below one, the normalized tail value is tiny. -/
theorem tail_value_bounds {r w : ℝ} (hl : 1359/2500≤r) (hr : r<6/11)
    (hg : 0<G r) (hw0 : 0<w) (hw1 : w<1) :
    -1/3000 < -G r*w/D r ∧ -G r*w/D r<0 := by
  have hb := interval_bounds hl hr hg
  have d0 : 0<D r := by linarith [hb.2.2.2.1]
  constructor
  · apply (lt_div_iff₀ d0).2
    have hgw : G r*w<G r := by nlinarith
    nlinarith [hb.2.2.1,hb.2.2.2.1]
  · exact div_neg_of_neg_of_pos (by nlinarith) d0

/-- At either exceptional first position, the multiplier is already small. -/
theorem early_multiplier {r : ℝ} (hl : 1359/2500≤r) (hr : r<6/11)
    (hg : 0<G r) {N : ℕ} (hN1 : 1≤N) (hN2 : N≤2) :
    G r/r^N<1/400 ∧ (N:ℝ)*G r/(r*D r)<1/500 := by
  have hb := interval_bounds hl hr hg
  have r0 : 0<r := by linarith [hb.1]
  have d0 : 0<D r := by linarith [hb.2.2.2.1]
  have nr : (N:ℝ)≤2 := by exact_mod_cast hN2
  constructor
  · interval_cases N <;> norm_num [pow_succ] <;>
      apply (div_lt_iff₀ (by positivity)).2 <;>
      nlinarith [hb.1,hb.2.2.1,sq_nonneg (r-1/2)]
  · apply (div_lt_iff₀ (mul_pos r0 d0)).2
    have ng : (N:ℝ)*G r≤2*G r := mul_le_mul_of_nonneg_right nr hg.le
    have rd : 2/5<r*D r := by nlinarith [mul_pos (by linarith : 0<r-1/2) (by linarith [hb.2.2.2.1] : 0<D r-4/5)]
    nlinarith [hb.2.2.1]

/-- The final upper derivative estimate is uniformly negative. -/
theorem positive_deviation_bound {r : ℝ} (hl : 1359/2500≤r) (hr : r<6/11) :
    r^2/(1-r)^2-2/r+2<0 := by
  have r0 : 0<r := by linarith
  have s0 : 0<1-r := by linarith
  have r2u : r^2<(6/11:ℝ)^2 := by gcongr
  have ratio : r^2/(1-r)^2<36/25 := by
    apply (div_lt_iff₀ (sq_pos_of_pos s0)).2
    nlinarith [sq_nonneg (r-6/11)]
  have inv : 11/3<2/r := by apply (lt_div_iff₀ r0).2; linarith
  linarith

/-- A negative deviation at the second coefficient forces a large derivative. -/
theorem negative_deviation_bound {r C : ℝ} (hl : 1359/2500≤r) (hr : r<6/11)
    (hC : -1/3000<C) :
    1<4*C/r+4/r-3-2*r-r^2-4*r^4/(1-r)^2 := by
  have r0 : 0<r := by linarith
  have s0 : 0<1-r := by linarith
  have r2u : r^2<(6/11:ℝ)^2 := by gcongr
  have r4u : r^4<(6/11:ℝ)^4 := by gcongr
  have sc : -1/375<4*C/r := by apply (lt_div_iff₀ r0).2; nlinarith
  have inv : 22/3<4/r := by apply (lt_div_iff₀ r0).2; linarith
  have ratio : 4*r^4/(1-r)^2<5184/3025 := by
    apply (div_lt_iff₀ (sq_pos_of_pos s0)).2
    have s2 : (5/11:ℝ)^2<(1-r)^2 := by gcongr; linarith
    nlinarith
  nlinarith

end ArithmeticTopology.HeightTwoDeviationBounds
#print axioms ArithmeticTopology.HeightTwoDeviationBounds.interval_bounds
#print axioms ArithmeticTopology.HeightTwoDeviationBounds.derivative_majorant
#print axioms ArithmeticTopology.HeightTwoDeviationBounds.tail_value_bounds
#print axioms ArithmeticTopology.HeightTwoDeviationBounds.early_multiplier
#print axioms ArithmeticTopology.HeightTwoDeviationBounds.positive_deviation_bound
#print axioms ArithmeticTopology.HeightTwoDeviationBounds.negative_deviation_bound
