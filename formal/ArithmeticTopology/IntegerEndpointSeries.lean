import ArithmeticTopology.InteriorTailActivation

/-! The explicit integer-endpoint series and its admissible interior-tail perturbation. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology
namespace ArithmeticTopology.IntegerEndpointSeries

def digits (p:ℤ) (n:ℕ):ℤ:=if n=0 then 2*p-1 else -(p-1)^2

theorem function_eq {p:ℤ} {z:ℂ} (hz:‖z‖<1) :
    RootSeries.integerDigitFunction (digits p) z=(1-(p:ℂ)*z)^2/(1-z) := by
  have hz1:1-z≠0 := by
    intro he
    have hez:z=1 := by linear_combination -he
    norm_num [hez] at hz
  have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left (-((p:ℂ)-1)^2*z^2)
  have hs : HasSum (fun n:ℕ=>(digits p n:ℂ)*z^(n+1))
      ((2*(p:ℂ)-1)*z-((p:ℂ)-1)^2*z^2/(1-z)) := by
    apply (hasSum_nat_add_iff' 1).mp
    convert hg using 1
    · ext n
      simp only [digits,show n+1≠0 by omega,↓reduceIte]
      push_cast
      ring
    · simp [digits,sum_range_succ]
      ring
  rw [RootSeries.integerDigitFunction,hs.tsum_eq]
  field_simp
  ring

theorem zero_and_derivative {p:ℤ} (hp:2≤p) :
    RootSeries.integerDigitFunction (digits p) ((p:ℂ)⁻¹)=0 ∧
    HasDerivAt (RootSeries.integerDigitFunction (digits p)) 0 ((p:ℂ)⁻¹) := by
  have hpR:(2:ℝ)≤p := by exact_mod_cast hp
  have hp0:(p:ℂ)≠0 := by exact_mod_cast (show p≠0 by omega)
  have hnorm:‖(p:ℂ)‖=(p:ℝ) := by rw [Complex.norm_intCast,abs_of_pos (by linarith)]
  have hz:‖(p:ℂ)⁻¹‖<1 := by rw [norm_inv,hnorm]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hz1:1-(p:ℂ)⁻¹≠0 := by
    intro he
    have hi:(p:ℂ)⁻¹=1 := by linear_combination -he
    have hp1:(p:ℂ)=1 := inv_eq_one.mp hi
    have : p=1 := by exact_mod_cast hp1
    omega
  constructor
  · rw [function_eq hz,mul_inv_cancel₀ hp0]; simp
  · have hn := (((hasDerivAt_id ((p:ℂ)⁻¹)).const_mul (p:ℂ)).const_sub 1).pow 2
    have hd := hn.div ((hasDerivAt_id ((p:ℂ)⁻¹)).const_sub 1) hz1
    have heq : RootSeries.integerDigitFunction (digits p) =ᶠ[𝓝 ((p:ℂ)⁻¹)]
        fun z:ℂ=>(1-(p:ℂ)*z)^2/(1-z) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with z hzn
      exact function_eq hzn
    have hf := hd.congr_of_eventuallyEq heq
    simpa [mul_inv_cancel₀ hp0] using hf

theorem integer_mem_core {p h:ℤ} (hp:2≤p) (hhead:2*p-1≤h)
    (htail:(p-1)^2+1≤h) : (p:ℂ)∈coreClosure h := by
  have hh:1≤h := by nlinarith [sq_nonneg (p-1)]
  have hd:∀n,|digits p n|≤h := by
    intro n
    dsimp [digits]
    split_ifs
    · rw [abs_of_nonneg (by omega : 0≤2*p-1)]; exact hhead
    · rw [abs_neg,abs_of_nonneg (sq_nonneg (p-1))]; omega
  have hstrict:∀ᶠ n in atTop,|digits p n|<h := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    simp only [digits,show n≠0 by omega,↓reduceIte,abs_neg,abs_of_nonneg (sq_nonneg (p-1))]
    omega
  have hpR:(2:ℝ)≤p := by exact_mod_cast hp
  have hz := zero_and_derivative hp
  have hi := InteriorTailActivation.mem_core_of_eventually_strict hh hd hstrict
    (r:=(p:ℝ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
    (by simpa using hz.1) (by simpa using hz.2)
  exact (coreClosure_inv_iff h (p:ℂ)).mp (by simpa using hi)

end ArithmeticTopology.IntegerEndpointSeries
#print axioms ArithmeticTopology.IntegerEndpointSeries.function_eq
#print axioms ArithmeticTopology.IntegerEndpointSeries.zero_and_derivative
#print axioms ArithmeticTopology.IntegerEndpointSeries.integer_mem_core
