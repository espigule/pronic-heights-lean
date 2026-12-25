import ArithmeticTopology.HeightTwoSmallGap
import ArithmeticTopology.PronicRealTrace

/-! The elementary height-two gap applied to actual series and root cores. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoGapTrace

/-- The complete normalized series equations are impossible in the gap. -/
theorem no_double_zero {x : ℝ} (hl : (39:ℝ)/20≤x) (hr : x<2)
    {d : ℕ→ℤ} (hd : ∀n,|d n|≤2)
    (hv : HasSum (fun n:ℕ=>(d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0) : False := by
  obtain ⟨s,hs,hb,ht⟩ := DoubleZeroOrbit.exists_bounded_orbit (h:=2)
    (by linarith : 1<x) hd hv hw
  exact HeightTwoSmallGap.no_bounded_orbit hl hr s d hs (by simpa using hb) hd ht

/-- The same exclusion holds at either signed real parameter. -/
theorem no_signed_double_zero {x : ℝ} (hl : (39:ℝ)/20≤|x|) (hr : |x|<2)
    {d : ℕ→ℤ} (hd : ∀n,|d n|≤2)
    (hv : HasSum (fun n:ℕ=>(d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0) : False := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx] at hl hr
    exact no_double_zero hl hr hd hv hw
  · have hx' : x<0 := lt_of_not_ge hx
    let e : ℕ→ℤ := fun n=>(-1)^(n+1)*d n
    have he n : |e n|≤2 := by simpa [e,abs_mul,abs_pow] using hd n
    have hid n : (e n:ℝ)*((-x)⁻¹)^(n+1)=(d n:ℝ)*(x⁻¹)^(n+1) := by
      calc
        _ = (d n:ℝ)*(((-1:ℝ)*(-x)⁻¹)^(n+1)) := by
          simp only [e,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_pow]
          ring
        _ = _ := by simp
    have hv' : HasSum (fun n:ℕ=>(e n:ℝ)*((-x)⁻¹)^(n+1)) 1 := by simpa only [hid] using hv
    have hw' : HasSum (fun n:ℕ=>(n+1:ℝ)*(e n:ℝ)*((-x)⁻¹)^(n+1)) 0 := by
      simpa only [mul_assoc,hid] using hw
    rw [abs_of_neg hx'] at hl hr
    exact no_double_zero hl hr he hv' hw'

/-- No actual real core point lies in the signed half-open gap. -/
theorem real_not_mem_core {x : ℝ} (hl : (39:ℝ)/20≤|x|) (hr : |x|<2) :
    (x:ℂ)∉coreClosure 2 := by
  intro hc
  obtain ⟨d,hd,hv,hw⟩ := RealAccumulation.real_core_has_value_and_weighted_sums
    (h:=2) (by norm_num) (show 1< |x| by linarith) hc
  exact no_signed_double_zero hl hr hd hv hw

/-- Actual height-two real core points below the global bound avoid a whole
neighbourhood of2, except for the endpoint whose inactivity is separate. -/
theorem real_core_small_or_endpoint {x : ℝ} (hc : (x:ℂ)∈coreClosure 2) :
    |x|<39/20 ∨ |x|=2 := by
  have hb : |x|≤2 := by simpa using PronicRealTrace.real_core_abs_le (q:=2) (by norm_num) hc
  by_cases hs : |x|<39/20
  · exact Or.inl hs
  · right
    by_contra he
    exact real_not_mem_core (le_of_not_gt hs) (lt_of_le_of_ne hb he) hc

end ArithmeticTopology.HeightTwoGapTrace
#print axioms ArithmeticTopology.HeightTwoGapTrace.no_double_zero
#print axioms ArithmeticTopology.HeightTwoGapTrace.no_signed_double_zero
#print axioms ArithmeticTopology.HeightTwoGapTrace.real_not_mem_core
#print axioms ArithmeticTopology.HeightTwoGapTrace.real_core_small_or_endpoint
