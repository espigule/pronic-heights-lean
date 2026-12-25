import ArithmeticTopology.DoubleZeroPersistence
import ArithmeticTopology.DoubleZeroEquations
import ArithmeticTopology.PronicRealTrace
import ArithmeticTopology.HeightTwoClassification

/-! Exact lower bounds and the exceptional five-symbol double-zero set. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ArithmeticTopology.DoubleZeroLiteralBounds
open DoubleZeroPersistence TribonacciParameter

theorem pronic_lower_bound {q : ℕ} (hq : 2 ≤ q) {r : ℝ}
    (hr : r ∈ doubleZeroParameters (q * (q - 1))) : (q : ℝ)⁻¹ ≤ r := by
  obtain ⟨hr0,hr1,d,hd,hz,hf⟩ := hr
  have hc : ((q * (q-1) : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ)-1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  obtain ⟨hv,hw⟩ := DoubleZeroEquations.hasSums (by positivity : (0 : ℤ) ≤ (q*(q-1) : ℕ))
    hd (by simpa [abs_of_pos hr0] using hr1) hz hf
  have hx : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hb := PronicRealTrace.integer_double_zero_bound hq hx
    (by simpa only [hc] using hd) (by simpa only [inv_inv] using hv)
    (by simpa only [inv_inv] using hw)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact (inv_le_comm₀ hr0 hq0).mp hb

def heightTwoDigits (n : ℕ) : ℤ := if n < 2 then 2 else -2

theorem height_two_function {z : ℂ} (hz : ‖z‖ < 1) :
    RootSeries.integerDigitFunction heightTwoDigits z =
      (1-2*z)^2*(1+z)/(1-z) := by
  have hz1 : 1-z ≠ 0 := by
    intro he
    have hez : z=1 := by linear_combination -he
    norm_num [hez] at hz
  have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left (-2*z^3)
  have hs : HasSum (fun n : ℕ => (heightTwoDigits n : ℂ)*z^(n+1))
      (2*z+2*z^2-2*z^3/(1-z)) := by
    apply (hasSum_nat_add_iff' 2).mp
    convert hg using 1
    · ext n
      simp only [heightTwoDigits, show ¬n+2<2 by omega, ↓reduceIte]
      push_cast
      ring
    · norm_num [heightTwoDigits, Finset.sum_range_succ]
      ring
  rw [RootSeries.integerDigitFunction, hs.tsum_eq]
  field_simp
  ring

theorem height_two_half_mem : (1/2 : ℝ) ∈ doubleZeroParameters 2 := by
  have hval : RootSeries.integerDigitFunction heightTwoDigits (1/2 : ℂ)=0 := by
    rw [height_two_function (by norm_num)]
    norm_num
  have hder : HasDerivAt (RootSeries.integerDigitFunction heightTwoDigits) 0 (1/2 : ℂ) := by
    have hn := ((((hasDerivAt_id (1/2 : ℂ)).const_mul 2).const_sub 1).pow 2).mul
      ((hasDerivAt_id (1/2 : ℂ)).const_add 1)
    have hd := hn.div ((hasDerivAt_id (1/2 : ℂ)).const_sub 1) (by norm_num : (1 : ℂ)-1/2 ≠ 0)
    have heq : RootSeries.integerDigitFunction heightTwoDigits =ᶠ[𝓝 (1/2 : ℂ)]
        fun z : ℂ => (1-2*z)^2*(1+z)/(1-z) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖(1/2 : ℂ)‖<1 by norm_num)] with z hzn
      exact height_two_function hzn
    have hf := hd.congr_of_eventuallyEq heq
    norm_num at hf
    exact hf
  refine ⟨by norm_num,by norm_num,heightTwoDigits,?_,?_,?_⟩
  · intro n
    simp only [heightTwoDigits]
    split_ifs <;> norm_num
  · simpa using hval
  · simpa using hder

theorem height_two_exterior_bound_or_endpoint {x : ℝ} (hx : 1<x)
    {d : ℕ → ℤ} (hd : ∀n, |d n|≤2)
    (hv : HasSum (fun n : ℕ => (d n : ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n : ℕ => (n+1 : ℝ)*(d n : ℝ)*(x⁻¹)^(n+1)) 0) :
    x≤rho ∨ x=2 := by
  have hx2 : x≤2 := by
    simpa using PronicRealTrace.integer_double_zero_bound (q:=2) (by norm_num) hx
      (by simpa using hd) hv hw
  by_cases he : x=2
  · exact Or.inr he
  left
  by_contra hn
  have hxρ : rho<x := lt_of_not_ge hn
  have hx2' : x<2 := lt_of_le_of_ne hx2 he
  by_cases hg : (39 : ℝ)/20≤x
  · exact HeightTwoGapTrace.no_double_zero hg hx2' hd hv hw
  by_cases hg' : (2500 : ℝ)/1359≤x
  · exact HeightTwoDoubleZeroExclusion.no_double_zero hg' (by linarith) hd hv hw
  have hpoly : 0<x^3-x^2-x-1 := by
    have hnot : ¬HeightTwoPhaseDynamics.cubic x≤0 := by
      rw [cubic_nonpos_iff hx.le]
      exact not_le_of_gt hxρ
    simpa only [HeightTwoPhaseDynamics.cubic] using lt_of_not_ge hnot
  have hy : (11 : ℝ)/6<x := by
    by_contra! hn
    have hp : 0≤x^2+5*x/6+19/36 := by positivity
    have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hp
    nlinarith
  have hx0 : 0<x := by linarith
  have hl : (1359 : ℝ)/2500≤x⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hx0).mpr
    linarith
  have hr : x⁻¹<(6 : ℝ)/11 := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ hx0).mpr
    linarith
  have hid : 1-x⁻¹-(x⁻¹)^2-(x⁻¹)^3=(x^3-x^2-x-1)/x^3 := by
    field_simp
    ring
  have hG : 0<1-x⁻¹-(x⁻¹)^2-(x⁻¹)^3 := by
    rw [hid]
    exact div_pos hpoly (pow_pos hx0 _)
  exact HeightTwoFirstDeviation.no_double_zero hl hr hG hd hv hw

/-- The exact five-symbol set, with its isolated endpoint retained. -/
theorem height_two_double_zero_iff {r : ℝ} :
    r ∈ doubleZeroParameters 2 ↔ r=1/2 ∨ rho⁻¹≤r ∧ r<1 := by
  constructor
  · rintro ⟨hr0,hr1,d,hd,hz,hf⟩
    obtain ⟨hv,hw⟩ := DoubleZeroEquations.hasSums (by norm_num : (0 : ℤ)≤2)
      hd (by simpa [abs_of_pos hr0] using hr1) hz hf
    have hx : 1<r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
    rcases height_two_exterior_bound_or_endpoint hx hd
      (by simpa only [inv_inv] using hv) (by simpa only [inv_inv] using hw) with hl|he
    · right
      exact ⟨(inv_le_comm₀ hr0 (by linarith [rho_bounds.2.2.1] : 0<rho)).mp hl,hr1⟩
    · left
      have hi := congrArg Inv.inv he
      simpa using hi
  · rintro (rfl|⟨hl,hr⟩)
    · exact height_two_half_mem
    · apply active_subset_double_zero (by norm_num : 1≤2)
      apply (active_iff_inner_core 2 r).mpr
      have hr0 : 0<r := lt_of_lt_of_le (inv_pos.mpr (by linarith [rho_bounds.2.2.1])) hl
      refine ⟨hr0,hr,HeightTwoClassification.positive_core_interval hl ?_⟩
      linarith [rho_bounds.2.2.1]

theorem height_two_double_zero_set :
    doubleZeroParameters 2 = {1/2} ∪ Ico rho⁻¹ 1 := by
  ext r
  simp only [height_two_double_zero_iff, mem_union, mem_singleton_iff, mem_Ico]

end ArithmeticTopology.DoubleZeroLiteralBounds
#print axioms ArithmeticTopology.DoubleZeroLiteralBounds.pronic_lower_bound
#print axioms ArithmeticTopology.DoubleZeroLiteralBounds.height_two_function
#print axioms ArithmeticTopology.DoubleZeroLiteralBounds.height_two_half_mem
#print axioms ArithmeticTopology.DoubleZeroLiteralBounds.height_two_exterior_bound_or_endpoint
#print axioms ArithmeticTopology.DoubleZeroLiteralBounds.height_two_double_zero_iff
#print axioms ArithmeticTopology.DoubleZeroLiteralBounds.height_two_double_zero_set
