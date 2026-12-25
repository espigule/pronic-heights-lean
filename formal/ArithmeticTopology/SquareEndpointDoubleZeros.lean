import ArithmeticTopology.SquareEndpointInactive
import ArithmeticTopology.IntegerEndpointSeries

/-! Existence, isolation and the exact equality case for the actual double-zero set. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.SquareEndpointDoubleZeros
open RealAccumulation DoubleZeroPersistence

theorem real_derivative_zero_secant_zero {h:ℤ} {d:ℕ→ℤ}
    (hd:∀n,|d n|≤h) {r:ℝ} (hr:|r|<1)
    (hder:HasDerivAt (RootSeries.integerDigitFunction d) 0 (r:ℂ)) : secantSeries d (r:ℂ)=0 := by
  have he : (∑'n:ℕ,(d n:ℂ)*(n+1:ℂ)*(r:ℂ)^n)=secantSeries d (r:ℂ) := by
    unfold secantSeries
    apply tsum_congr
    intro n
    rw [powerSecant_ofReal]
    ring
  have hdR:∀n,|(d n:ℝ)|≤(h:ℝ) := by intro n; exact_mod_cast hd n
  have hf := (Continuation.hasDerivAt_complex_digit_series
    (by simpa using hr : ‖(r:ℂ)‖<1) hdR).const_sub 1
  have hf' : HasDerivAt (RootSeries.integerDigitFunction d) (-secantSeries d (r:ℂ)) (r:ℂ) := by
    simpa only [RootSeries.integerDigitFunction,Complex.ofReal_intCast,he] using hf
  have hu := hf'.unique hder
  simpa only [neg_eq_zero] using hu

theorem endpoint_mem_double_zeros {q:ℕ} (hq:3≤q) :
    ((q:ℝ)+1)⁻¹∈doubleZeroParameters (q^2) := by
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  have hqZ:(3:ℤ)≤q := by exact_mod_cast hq
  refine ⟨by positivity,inv_lt_one_of_one_lt₀ (by linarith),IntegerEndpointSeries.digits ((q:ℤ)+1),?_,?_,?_⟩
  · intro n
    dsimp [IntegerEndpointSeries.digits]
    split_ifs
    · rw [abs_of_nonneg (by omega : 0≤2*((q:ℤ)+1)-1)]
      push_cast
      nlinarith [sq_nonneg ((q:ℤ)-3)]
    · rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
      push_cast
      ring_nf
      exact le_rfl
  · simpa using (IntegerEndpointSeries.zero_and_derivative (p:=(q:ℤ)+1) (by omega)).1
  · simpa using (IntegerEndpointSeries.zero_and_derivative (p:=(q:ℤ)+1) (by omega)).2

theorem endpoint_isolated {q:ℕ} (hq:3≤q) : ∃ε:ℝ,0<ε ∧
    ∀r∈doubleZeroParameters (q^2),|r-((q:ℝ)+1)⁻¹|<ε → r=((q:ℝ)+1)⁻¹ := by
  obtain ⟨ε,hε,he⟩ := SquareEndpointWitnesses.isolated_value_secant_zero hq
  refine ⟨ε,hε,?_⟩
  rintro r ⟨hr0,hr1,d,hd,hv,hder⟩ hr
  have hs := real_derivative_zero_secant_zero hd (by simpa [abs_of_pos hr0] using hr1) hder
  have hc := he (z:=(r:ℂ))
    (by rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]; exact hr)
    (by simpa only [Nat.cast_pow] using hd) hv hs
  have hreal := Complex.ofReal_injective hc
  simpa only [SquareEndpointWitnesses.center] using hreal

theorem universal_endpoint_iff {h:ℕ} (hh:1≤h) :
    (1+Real.sqrt (h:ℝ))⁻¹∈doubleZeroParameters h ↔ ∃q:ℕ,3≤q ∧ h=q^2 := by
  constructor
  · rintro ⟨hr0,hr1,d,hd,hv,hder⟩
    have hr:|(1+Real.sqrt (h:ℝ))⁻¹|<1 := by simpa [abs_of_pos hr0] using hr1
    have hs := real_derivative_zero_secant_zero hd hr hder
    have hvw := real_zero_secant_hasSum (by positivity : (0:ℤ)≤h) hd hr hv hs
    obtain ⟨q,hq,hH,_,_⟩ := SquareEndpointRigidity.universal_equality_digits hh hd hvw.1 hvw.2
    exact ⟨q,hq,hH⟩
  · rintro ⟨q,hq,rfl⟩
    have hroot:Real.sqrt ((q^2:ℕ):ℝ)=(q:ℝ) := by
      rw [Nat.cast_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg q)]
    simpa only [hroot,add_comm 1 (q:ℝ)] using endpoint_mem_double_zeros hq

end ArithmeticTopology.SquareEndpointDoubleZeros
#print axioms ArithmeticTopology.SquareEndpointDoubleZeros.real_derivative_zero_secant_zero
#print axioms ArithmeticTopology.SquareEndpointDoubleZeros.endpoint_mem_double_zeros
#print axioms ArithmeticTopology.SquareEndpointDoubleZeros.endpoint_isolated
#print axioms ArithmeticTopology.SquareEndpointDoubleZeros.universal_endpoint_iff
