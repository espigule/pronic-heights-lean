import ArithmeticTopology.SquareEndpointRigidity
import ArithmeticTopology.SecondSecantZero

/-! Sign and rigidity of the second divided difference at square endpoints. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace ArithmeticTopology.SquareEndpointSecant
open RealAccumulation MonicRootSeries SecondSecant SecondSecantZero HeightTwoReferenceSeries

theorem second_secant_nonpos_of_distinct {h:ℤ} (hh:0≤h) {d:ℕ→ℤ} (hd:∀n,|d n|≤h)
    {z:ℂ} {t r:ℝ} (hr0:0≤r) (hr1:r<1) (ht:|t|≤r) (hz:‖z‖≤r)
    (hne:z≠(t:ℂ)) (hf:RootSeries.integerDigitFunction d z=0) (hs:secantSeries d z=0)
    (hcenter:(RootSeries.integerDigitFunction d (t:ℂ)).re≤0) :
    (series d z (t:ℂ)).re≤0 := by
  have he := series_identity hh hd hr0 hr1 (by simpa using ht : ‖(t:ℂ)‖≤r) hz
  rw [hf,hs,mul_zero,sub_zero,sub_zero] at he
  have hprod : (z-(t:ℂ))*(conj z-(t:ℂ))=(Complex.normSq (z-(t:ℂ)):ℂ) := by
    simpa using Complex.mul_conj (z-(t:ℂ))
  rw [hprod] at he
  have hrE := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hrE
  have hpos : 0<Complex.normSq (z-(t:ℂ)) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hne)
  nlinarith

theorem center_value_nonpos {q:ℕ} (hq:3≤q) {d:ℕ→ℤ}
    (hd:∀n,|d n|≤(q:ℤ)^2) (h0:d 0=2*(q:ℤ)+1) :
    (RootSeries.integerDigitFunction d (Complex.ofReal (((q:ℝ)+1)⁻¹))).re≤0 := by
  let t:ℝ:=((q:ℝ)+1)⁻¹
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  have ht0:0<t := by dsimp [t]; positivity
  have ht1:t<1 := by dsimp [t]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have htn:‖t‖<1 := by simpa only [Real.norm_eq_abs,abs_of_pos ht0] using ht1
  have hb n : |(d n:ℝ)|≤(q:ℝ)^2 := by exact_mod_cast hd n
  have hs := bounded_summable ht0.le ht1 hb
  have sh := hs.tsum_eq_zero_add
  simp only [pow_zero,mul_one,h0,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_one] at sh
  have geo : HasSum (fun n:ℕ=>-((q:ℝ)^2)*t^(n+1)) (-((q:ℝ)^2)*t/(1-t)) := by
    convert (hasSum_geometric_of_norm_lt_one htn).mul_left (-((q:ℝ)^2)*t) using 1
    · ext n; rw [pow_succ]; ring
  have low : -((q:ℝ)^2)*t/(1-t)≤∑'n:ℕ,(d (n+1):ℝ)*t^(n+1) := by
    rw [←geo.tsum_eq]
    exact geo.summable.tsum_le_tsum (fun n=>mul_le_mul_of_nonneg_right
      (by exact_mod_cast (abs_le.mp (hd (n+1))).1) (by positivity))
      ((summable_nat_add_iff 1).2 hs)
  have hconst : t*(2*(q:ℝ)+1-((q:ℝ)^2)*t/(1-t))=1 := by
    dsimp [t]
    field_simp
    ring
  have hv : (RootSeries.integerDigitFunction d (t:ℂ)).re=
      1-t*(∑'n:ℕ,(d n:ℝ)*t^n) := by
    have hc := bounded_terms_summable d hd (by simpa using htn : ‖(t:ℂ)‖<1)
    rw [RootSeries.integerDigitFunction,Complex.sub_re,Complex.one_re,Complex.re_tsum hc,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ,←Complex.ofReal_pow]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.intCast_re,Complex.intCast_im,mul_zero,sub_zero,zero_mul]
    ring
  change (RootSeries.integerDigitFunction d (t:ℂ)).re≤0
  rw [hv,sh]
  have hl2 : -((q:ℝ)^2*t/(1-t))≤∑'n:ℕ,(d (n+1):ℝ)*t^(n+1) := by
    simpa only [neg_mul,neg_div] using low
  have hlo := mul_le_mul_of_nonneg_left hl2 ht0.le
  nlinarith only [hconst,hlo]

theorem endpoint_second_secant_pos {q:ℕ} (hq:3≤q) {d:ℕ→ℤ}
    (htail:∀n,d (n+1)= -((q:ℤ)^2)) :
    0<(series d (Complex.ofReal (((q:ℝ)+1)⁻¹)) (Complex.ofReal (((q:ℝ)+1)⁻¹))).re := by
  let t:ℝ:=((q:ℝ)+1)⁻¹
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  have ht0:0<t := by dsimp [t]; positivity
  have ht1:t<1 := by dsimp [t]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have htn:‖(t:ℂ)‖<1 := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht0] using ht1
  have hg : HasSum (fun n:ℕ=>power (t:ℂ) n (t:ℂ)) ((1-(t:ℂ))⁻¹^3) := by
    convert hasSum_choose_mul_geometric_of_norm_lt_one 2 htn using 1
    · ext n; simpa using power_diagonal t n
    · simp only [one_div,inv_pow]
  have he : series d (t:ℂ) (t:ℂ)=(q:ℂ)^2*((1-(t:ℂ))⁻¹^3) := by
    rw [series]
    have heq : (fun n:ℕ=>(d (n+1):ℂ)*power (t:ℂ) n (t:ℂ))=
        fun n:ℕ=>-((q:ℂ)^2)*power (t:ℂ) n (t:ℂ) := by
      funext n; rw [htail]; push_cast; rfl
    rw [heq,tsum_mul_left,hg.tsum_eq]
    ring
  change 0<(series d (t:ℂ) (t:ℂ)).re
  rw [he]
  have hc : (q:ℂ)^2*((1-(t:ℂ))⁻¹^3)=(((q:ℝ)^2*(1-t)⁻¹^3:ℝ):ℂ) := by push_cast; rfl
  rw [hc,Complex.ofReal_re]
  exact mul_pos (sq_pos_of_pos (by linarith : (0:ℝ)<q)) (pow_pos (inv_pos.mpr (by linarith)) 3)

end ArithmeticTopology.SquareEndpointSecant
#print axioms ArithmeticTopology.SquareEndpointSecant.second_secant_nonpos_of_distinct
#print axioms ArithmeticTopology.SquareEndpointSecant.center_value_nonpos
#print axioms ArithmeticTopology.SquareEndpointSecant.endpoint_second_secant_pos
