import ArithmeticTopology.HeightTwoCompactExclusion
import ArithmeticTopology.HeightTwoFirstDeviation

/-! The actual signed real core satisfies the Tribonacci cubic bound,
apart from the isolated candidate whose inactivity is proved separately. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoCubicTrace

private theorem cubic_positive_radius {x:ℝ} (hx:0≤x)
    (hg:0<x^3-x^2-x-1) : 11/6<x := by
  by_contra! hn
  have hp : 0≤x^2+5*x/6+19/36 := by positivity
  have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hp
  nlinarith

private theorem reciprocal_cubic {y:ℝ} (hy:y≠0) :
    1-y⁻¹-(y⁻¹)^2-(y⁻¹)^3=(y^3-y^2-y-1)/y^3 := by
  field_simp [hy]
  ring

/-- All analytic and finite exclusion inputs are applied to actual core
membership, with the radius and series normalization derived internally. -/
theorem real_core_cubic_nonpos_or_endpoint {x:ℝ} (hc:(x:ℂ)∈coreClosure 2) :
    |x|^3-|x|^2-|x|-1≤0 ∨ |x|=2 := by
  rcases HeightTwoCompactExclusion.real_core_small_or_endpoint hc with hb|he
  · left
    by_contra! hg
    have hy := cubic_positive_radius (abs_nonneg x) hg
    have hy0 : 0< |x| := by linarith
    have ha : ((|x|:ℝ):ℂ)∈coreClosure 2 := by
      by_cases hx:0≤x
      · simpa only [abs_of_nonneg hx] using hc
      · have hn:x<0 := lt_of_not_ge hx
        simpa [abs_of_neg hn] using RootSymmetry.core_neg_mem hc
    obtain ⟨d,hd,hv,hw⟩ := RealAccumulation.real_core_has_value_and_weighted_sums
      (h:=2) (by norm_num) (show 1< |(|x|:ℝ)| by rw [abs_abs]; linarith) ha
    have hl : (1359:ℝ)/2500≤(|x|:ℝ)⁻¹ := by
      rw [←one_div]
      apply (le_div_iff₀ hy0).mpr
      linarith
    have hr : (|x|:ℝ)⁻¹<6/11 := by
      rw [←one_div]
      apply (div_lt_iff₀ hy0).mpr
      linarith
    have hid : 1-(|x|:ℝ)⁻¹-((|x|:ℝ)⁻¹)^2-((|x|:ℝ)⁻¹)^3=
        (|x|^3-|x|^2-|x|-1)/|x|^3 := reciprocal_cubic (ne_of_gt hy0)
    have hG : 0<1-(|x|:ℝ)⁻¹-((|x|:ℝ)⁻¹)^2-((|x|:ℝ)⁻¹)^3 := by
      rw [hid]
      exact div_pos hg (pow_pos hy0 _)
    exact HeightTwoFirstDeviation.no_double_zero hl hr hG hd hv hw
  · exact Or.inr he

/-- Outside the cubic bound, the only remaining candidate is the isolated
endpoint of modulus two. -/
theorem real_not_mem_core_of_cubic_pos {x:ℝ}
    (hg:0< |x|^3-|x|^2-|x|-1) (hne:|x|≠2) : (x:ℂ)∉coreClosure 2 := by
  intro hc
  rcases real_core_cubic_nonpos_or_endpoint hc with hh|hh
  · linarith
  · exact hne hh

end ArithmeticTopology.HeightTwoCubicTrace
#print axioms ArithmeticTopology.HeightTwoCubicTrace.real_core_cubic_nonpos_or_endpoint
#print axioms ArithmeticTopology.HeightTwoCubicTrace.real_not_mem_core_of_cubic_pos
