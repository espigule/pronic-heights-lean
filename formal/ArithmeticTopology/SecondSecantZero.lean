import ArithmeticTopology.SecondSecant
import ArithmeticTopology.HeightTwoReferenceSeries

noncomputable section
open Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace ArithmeticTopology.SecondSecantZero
open SecondSecant RealAccumulation MonicRootSeries HeightTwoReferenceSeries

/-- The second divided difference is fixed by the values and the conjugate secant. -/
theorem series_identity {h : ℤ} (hh : 0≤h) {d : ℕ→ℤ} (hd : ∀n,|d n|≤h)
    {z t : ℂ} {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (ht : ‖t‖≤r) (hz : ‖z‖≤r) :
    RootSeries.integerDigitFunction d t-RootSeries.integerDigitFunction d z-
      (z-t)*secantSeries d z=(z-t)*(conj z-t)*series d z t := by
  have z1 : ‖z‖<1 := hz.trans_lt hr1
  have t1 : ‖t‖<1 := ht.trans_lt hr1
  have zs := bounded_terms_summable d hd z1
  have ts := bounded_terms_summable d hd t1
  have ss := secantSeries_summable hh hd z1
  have qs := series_summable hh hd hr0 hr1 ht hz
  have ztail := (summable_nat_add_iff 1).2 zs
  have ttail := (summable_nat_add_iff 1).2 ts
  have stail := (summable_nat_add_iff 1).2 ss
  have he : (∑'n : ℕ,(d (n+1):ℂ)*z^(n+2))-(∑'n : ℕ,(d (n+1):ℂ)*t^(n+2))-
      (z-t)*(∑'n : ℕ,(d (n+1):ℂ)*powerSecant (n+1) z)=
      (z-t)*(conj z-t)*series d z t := by
    conv_rhs => rw [series,mul_neg,←neg_mul,←tsum_mul_left]
    conv_lhs => rw [←tsum_mul_left,←ztail.tsum_sub ttail,←(ztail.sub ttail).tsum_sub (stail.mul_left (z-t))]
    apply tsum_congr
    intro n
    have hi := congrArg (fun u : ℂ=>(d (n+1):ℂ)*u) (power_identity n z t)
    linear_combination hi
  have eZ := zs.tsum_eq_zero_add
  have eT := ts.tsum_eq_zero_add
  have eS := ss.tsum_eq_zero_add
  have hs0 : powerSecant 0 z=1 := by simp [powerSecant]
  rw [hs0,mul_one] at eS
  simp only [zero_add,pow_one] at eZ eT
  dsimp [RootSeries.integerDigitFunction,secantSeries]
  rw [eZ,eT,eS]
  linear_combination he

/-- A nonreal zero with nonpositive real-center value has nonpositive second secant. -/
theorem second_secant_nonpos {h : ℤ} (hh : 0≤h) {d : ℕ→ℤ} (hd : ∀n,|d n|≤h)
    {z : ℂ} {t r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (ht : |t|≤r) (hz : ‖z‖≤r)
    (him : z.im≠0) (hf : RootSeries.integerDigitFunction d z=0)
    (hcenter : (RootSeries.integerDigitFunction d (t:ℂ)).re≤0) :
    (series d z (t:ℂ)).re≤0 := by
  have hs := secantSeries_zero_of_nonreal_zero hd (hz.trans_lt hr1) him hf
  have he := series_identity hh hd hr0 hr1 (by simpa using ht : ‖(t:ℂ)‖≤r) hz
  rw [hf,hs,mul_zero,sub_zero,sub_zero] at he
  have hprod : (z-(t:ℂ))*(conj z-(t:ℂ))=(Complex.normSq (z-(t:ℂ)):ℂ) := by
    simpa using Complex.mul_conj (z-(t:ℂ))
  rw [hprod] at he
  have hrE := congrArg Complex.re he
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hrE
  have hn : z-(t:ℂ)≠0 := by
    intro heq
    have hzEq := sub_eq_zero.mp heq
    apply him
    rw [hzEq]
    rfl
  have hpos : 0<Complex.normSq (z-(t:ℂ)) := Complex.normSq_pos.mpr hn
  nlinarith

/-- The forced initial two digits put the real-center value on the correct side. -/
theorem half_value_nonpos {d : ℕ→ℤ} (hd : ∀n,|d n|≤2) (h0 : d 0=2) (h1 : d 1=2) :
    (RootSeries.integerDigitFunction d (1/2:ℂ)).re≤0 := by
  have hb n : |(d n:ℝ)|≤2 := by exact_mod_cast hd n
  have hs := bounded_summable (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) hb
  have sh := hs.sum_add_tsum_nat_add 2
  norm_num [Finset.sum_range_succ,h0,h1] at sh
  have lo n : (-2:ℝ)≤d (n+2) := by exact_mod_cast (abs_le.mp (hd (n+2))).1
  have geo : HasSum (fun n : ℕ=>(-2:ℝ)*(1/2)^(n+2)) (-1) := by
    convert (hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left (-1/2) using 1
    · ext n
      rw [pow_add]
      norm_num
      ring
    · norm_num
  have low : -1≤∑'n : ℕ,(d (n+2):ℝ)*(1/2)^(n+2) := by
    rw [←geo.tsum_eq]
    exact geo.summable.tsum_le_tsum (fun n=>mul_le_mul_of_nonneg_right (lo n) (by positivity))
      ((summable_nat_add_iff 2).2 hs)
  have total : 2≤∑'n : ℕ,(d n:ℝ)*(1/2)^n := by linarith
  have hv : (RootSeries.integerDigitFunction d (1/2:ℂ)).re=
      1-(1/2)*(∑'n : ℕ,(d n:ℝ)*(1/2)^n) := by
    have hc := bounded_terms_summable d hd (by norm_num : ‖(1/2:ℂ)‖<1)
    rw [RootSeries.integerDigitFunction,Complex.sub_re,Complex.one_re,Complex.re_tsum hc,←tsum_mul_left]
    congr 1
    apply tsum_congr
    intro n
    rw [pow_succ]
    have hp : ((1/2:ℂ)^n).re=(1/2:ℝ)^n := by
      have hcast : ((1/2:ℝ):ℂ)=(1/2:ℂ) := by norm_num
      rw [←hcast,←Complex.ofReal_pow,Complex.ofReal_re]
    norm_num [Complex.mul_re,Complex.mul_im,hp]
    ring
  rw [hv]
  linarith

/-- The unique endpoint address has a strictly positive second divided difference. -/
theorem endpoint_second_secant {d : ℕ→ℤ} (hd : ∀n,|d n|≤2)
    (h1 : d 1=2) (htail : ∀n,d (n+2)= -2) : series d (1/2:ℂ) (1/2:ℂ)=12 := by
  have hg : HasSum (fun n : ℕ=>power (1/2:ℂ) n (1/2:ℂ)) (8:ℂ) := by
    convert hasSum_choose_mul_geometric_of_norm_lt_one 2 (by norm_num : ‖(1/2:ℂ)‖<1) using 1
    · ext n
      simpa using power_diagonal (1/2:ℝ) n
    · norm_num
  have hp := hg.summable.tsum_eq_zero_add
  rw [hg.tsum_eq] at hp
  norm_num [power] at hp
  have hq := series_summable (by norm_num : (0:ℤ)≤2) hd (r:=3/4)
    (by norm_num) (by norm_num) (by norm_num : ‖(1/2:ℂ)‖≤3/4) (by norm_num : ‖(1/2:ℂ)‖≤3/4)
  have hs := hq.tsum_eq_zero_add
  have tail : (∑'n : ℕ,(d (n+1+1):ℂ)*power (1/2:ℂ) (n+1) (1/2:ℂ))=
      (-2:ℂ)*(∑'n : ℕ,power (1/2:ℂ) (n+1) (1/2:ℂ)) := by
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    simp only [show n+1+1=n+2 by omega,htail,Int.cast_neg,Int.cast_ofNat]
  rw [tail] at hs
  norm_num [h1,power] at hs
  dsimp [series]
  rw [hs]
  linear_combination -2*hp

end ArithmeticTopology.SecondSecantZero
#print axioms ArithmeticTopology.SecondSecantZero.series_identity
#print axioms ArithmeticTopology.SecondSecantZero.second_secant_nonpos
#print axioms ArithmeticTopology.SecondSecantZero.half_value_nonpos
#print axioms ArithmeticTopology.SecondSecantZero.endpoint_second_secant
