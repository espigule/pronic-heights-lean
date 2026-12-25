import ArithmeticTopology.DeepEscapeDoubleZero
import ArithmeticTopology.HeightTwoCompactExclusion

noncomputable section
namespace ArithmeticTopology.HeightTwoDoubleZeroExclusion
open BoundedEscapeChecker HeightTwoCompactExclusion

/-- The complete21-cell certificate excludes all normalized height-two
double-zero equations, independently of actual-core membership. -/
theorem no_double_zero {x : ℝ} (hl : (2500:ℝ)/1359≤x) (hr : x≤39/20)
    {d : ℕ→ℤ} (hd : ∀n, |d n|≤2)
    (hv : HasSum (fun n:ℕ=>(d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0) : False := by
  let t := (x-2500/1359)/(39/20-2500/1359)
  have ht0 : 0≤t := by dsimp [t]; exact div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have ht1 : t≤1 := by dsimp [t]; apply (div_le_one (by norm_num : (0:ℝ)<39/20-2500/1359)).mpr; linarith
  apply DeepEscapeDoubleZero.checked_arc_no_double_zero arc cells chain_checked cells_checked ht0 ht1
    (x:=x) ?_ ?_ (by linarith) (by simpa using hd) hv hw
  · simp only [arcX,arc]
    dsimp [t]
    field_simp
    ring
  · simp [arcT,arc]

/-- Reflection gives the same full double-zero exclusion on both signed
reciprocal parameter intervals. -/
theorem no_signed_double_zero {x : ℝ} (hl : (2500:ℝ)/1359≤|x|) (hr : |x|≤39/20)
    {d : ℕ→ℤ} (hd : ∀n, |d n|≤2)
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
end ArithmeticTopology.HeightTwoDoubleZeroExclusion
#print axioms ArithmeticTopology.HeightTwoDoubleZeroExclusion.no_double_zero
#print axioms ArithmeticTopology.HeightTwoDoubleZeroExclusion.no_signed_double_zero
