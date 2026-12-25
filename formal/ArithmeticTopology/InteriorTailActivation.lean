import ArithmeticTopology.DoubleZeroPersistence

/-! A nonsaturated tail at a genuine double zero admits nonreal perturbations
within the same integer alphabet. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.InteriorTailActivation

theorem mem_core_of_eventually_strict {h:ℤ} (hh:1≤h) {d:ℕ→ℤ}
    (hd:∀n,|d n|≤h) (hstrict:∀ᶠ n in atTop,|d n|<h) {r:ℝ}
    (hr0:0<r) (hr1:r<1) (hz:RootSeries.integerDigitFunction d (r:ℂ)=0)
    (hder:HasDerivAt (RootSeries.integerDigitFunction d) 0 (r:ℂ)) :
    (r:ℂ)∈coreClosure h := by
  by_contra hinactive
  obtain ⟨ε,hε,hpert⟩ := NonrealPerturbation.exists_sign_eventually_nonreal_zeros
    (RootSeries.integerDigitFunction_differentiableOn d hd)
    (by simp [RootSeries.integerDigitFunction_zero]) hr0 hr1 hz hder
  have hcompl : (coreClosure h)ᶜ∈𝓝 (r:ℂ) :=
    (show IsClosed (coreClosure h) from isClosed_closure).isOpen_compl.mem_nhds hinactive
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hcompl
  obtain ⟨N,hN⟩ := eventually_atTop.mp hstrict
  have hev : ∀ᶠ n in atTop, N+1≤n := eventually_ge_atTop (N+1)
  obtain ⟨n,hn,hnN⟩ := (hpert δ hδ).and hev |>.exists
  have hn1:1≤n := by omega
  have habs:|d (n-1)+(-ε)|≤h := by
    have hdstrict := hN (n-1) (by omega)
    have heabs:|-ε|=1 := by rcases hε with rfl|rfl <;> norm_num
    calc
      |d (n-1)+(-ε)| ≤ |d (n-1)|+|-ε| := abs_add _ _
      _ ≤ h := by rw [heabs]; omega
  obtain ⟨z,hzn,hzi,hzd,hzero⟩ := hn
  let d':ℕ→ℤ:=Function.update d (n-1) (d (n-1)+(-ε))
  have hdb:∀k,|d' k|≤h := PerturbationScaling.update_digit_bound hd (n-1) habs
  have hF:RootSeries.integerDigitFunction d' z=0 := by
    rw [PerturbationScaling.integer_digit_function_update hd (n-1) (-ε) hzn]
    rw [show n-1+1=n by omega]
    simpa only [Int.cast_neg,neg_mul,sub_neg_eq_add] using hzero
  have hrz := RootSeries.bounded_integer_series_zero_mem_rootClosure hh d' hdb hzn hF
  exact hball hzd (GeometricInputs.nonreal_rootClosure_mem_core hrz hzi)

end ArithmeticTopology.InteriorTailActivation
#print axioms ArithmeticTopology.InteriorTailActivation.mem_core_of_eventually_strict
