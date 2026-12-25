import ArithmeticTopology.SquareEndpointDoubleZeros
import ArithmeticTopology.RootSymmetry

/-! The universal real antenna begins at the closed bound, for every height. -/
noncomputable section
open Set
namespace ArithmeticTopology.ClosedUniversalTail

theorem universal_endpoint_not_mem_core {h:ℕ} (hh:1≤h) :
    (Complex.ofReal (1+Real.sqrt (h:ℝ)))∉coreClosure (h:ℤ) := by
  intro hc
  have hhR:(0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hr:0<Real.sqrt (h:ℝ) := Real.sqrt_pos.mpr hhR
  have hx:1< |1+Real.sqrt (h:ℝ)| := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨d,hd,hv,hw⟩ := RealAccumulation.real_core_has_value_and_weighted_sums hh hx hc
  obtain ⟨q,hq,hH,_,_⟩ := SquareEndpointRigidity.universal_equality_digits hh hd hv hw
  have hsqrt:Real.sqrt (h:ℝ)=(q:ℝ) := by
    rw [hH,Nat.cast_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg q)]
  apply SquareEndpointInactive.endpoint_not_mem_core hq
  rw [hsqrt] at hc
  simpa only [hH,Nat.cast_pow,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_natCast,add_comm] using hc

theorem real_core_strict_bound {h:ℕ} (hh:1≤h) {x:ℝ}
    (hc:(x:ℂ)∈coreClosure (h:ℤ)) : |x|<1+Real.sqrt (h:ℝ) := by
  have hhR:(0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hr:0<Real.sqrt (h:ℝ) := Real.sqrt_pos.mpr hhR
  by_cases hx:1< |x|
  · have hb := UniversalDoubleZeroBound.real_core_bound hh hx hc
    apply lt_of_le_of_ne hb
    intro he
    have habs:(Complex.ofReal |x|)∈coreClosure (h:ℤ) := by
      by_cases hx0:0≤x
      · simpa only [abs_of_nonneg hx0] using hc
      · simpa only [abs_of_neg (lt_of_not_ge hx0),Complex.ofReal_neg] using RootSymmetry.core_neg_mem hc
    rw [he] at habs
    exact universal_endpoint_not_mem_core hh habs
  · linarith

theorem closed_real_antenna {h:ℕ} (hh:1≤h) {x:ℝ}
    (hl:1+Real.sqrt (h:ℝ)≤|x|) (hu:|x|≤(h:ℝ)+1) :
    (x:ℂ)∈rootClosure (h:ℤ) ∧ (x:ℂ)∉coreClosure (h:ℤ) ∧
    (x:ℂ)∈frontier (rootClosure (h:ℤ)) := by
  have hhR:(0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hr:0<Real.sqrt (h:ℝ) := Real.sqrt_pos.mpr hhR
  have hx:1< |x| := by linarith
  have hm := (RealSlice.exterior_real_root_iff hh hx).mpr hu
  have hn:(x:ℂ)∉coreClosure (h:ℤ) := fun hc=>not_lt_of_ge hl (real_core_strict_bound hh hc)
  refine ⟨hm,hn,?_⟩
  rw [(show IsClosed (rootClosure (h:ℤ)) from isClosed_closure).frontier_eq]
  exact ⟨hm,fun hi=>hn (GeometricInputs.interior_rootClosure_subset_core (h:ℤ) hi)⟩

end ArithmeticTopology.ClosedUniversalTail
#print axioms ArithmeticTopology.ClosedUniversalTail.universal_endpoint_not_mem_core
#print axioms ArithmeticTopology.ClosedUniversalTail.real_core_strict_bound
#print axioms ArithmeticTopology.ClosedUniversalTail.closed_real_antenna
