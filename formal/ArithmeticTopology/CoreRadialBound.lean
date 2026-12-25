import ArithmeticTopology.SupportCoordinateBounds

/-! The sharp radial support bound for the actual whole-plane core. -/
noncomputable section
open Set
namespace ArithmeticTopology.CoreRadialBound
open FinitePrefixExclusion SupportCoordinateBounds

/-- Every nonreal exterior point of the actual full root closure obeys the
radial bound forced by its marked imaginary tail coordinate. -/
theorem nonreal_rootClosure_norm_bound {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (hi : c.im ≠ 0) (hr : c ∈ rootClosure (h : ℤ)) :
    ‖c‖ ≤ 1+Real.sqrt (h : ℝ) := by
  by_cases hc : ‖c‖ ≤ 1
  · exact hc.trans (by nlinarith [Real.sqrt_nonneg (h : ℝ)])
  · have hc1 : 1 < ‖c‖ := lt_of_not_ge hc
    obtain ⟨d,hd,hs⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hh hc1).mp hr
    let a : Address h := fun n => ⟨d n,abs_le.mp (hd n)⟩
    have ha : seriesValue c a=1 := hs.tsum_eq
    have ht : tailValue c a=c := by rw [tailValue_eq_mul_seriesValue hc1 a,ha,mul_one]
    have hb := state_v_bound hc1 hi a
    rw [ht,state_initial c hi] at hb
    norm_num at hb
    have hd0 : 0<(‖c‖-1)^2 := sq_pos_of_pos (sub_pos.mpr hc1)
    have hsquare : (‖c‖-1)^2 ≤ (h : ℝ) := by
      have he := (le_div_iff₀ hd0).mp hb
      simpa using he
    have hsq := Real.sq_sqrt (Nat.cast_nonneg h : (0:ℝ) ≤ h)
    nlinarith [Real.sqrt_nonneg (h : ℝ)]

/-- The full actual core, including real contacts and the reciprocal inner
region, lies in the closed disk of radius one plus square root of the height. -/
theorem core_norm_bound {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (hc : c ∈ coreClosure (h : ℤ)) : ‖c‖ ≤ 1+Real.sqrt (h : ℝ) := by
  have hsub : nonrealRootSet (h : ℤ) ⊆ {z : ℂ | ‖z‖ ≤ 1+Real.sqrt (h : ℝ)} := by
    intro z hz
    exact nonreal_rootClosure_norm_bound hh hz.2 (subset_closure hz.1)
  exact closure_minimal hsub (isClosed_le continuous_norm continuous_const) hc

/-- A strict radial inequality excludes actual core membership. -/
theorem not_mem_core_of_radial_bound {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (hc : 1+Real.sqrt (h : ℝ)<‖c‖) : c ∉ coreClosure (h : ℤ) := by
  intro hm
  exact not_lt_of_ge (core_norm_bound hh hm) hc

end ArithmeticTopology.CoreRadialBound
#print axioms ArithmeticTopology.CoreRadialBound.nonreal_rootClosure_norm_bound
#print axioms ArithmeticTopology.CoreRadialBound.core_norm_bound
#print axioms ArithmeticTopology.CoreRadialBound.not_mem_core_of_radial_bound
