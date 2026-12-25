import ArithmeticTopology.RealAccumulation
import ArithmeticTopology.RealSlice
import ArithmeticTopology.GeometricInputs
import Mathlib.Data.Real.Sqrt

/-! The universal double-zero bound and the actual real antennas.
The bound follows by subtracting the convergent value and weighted derivative
series and comparing with the explicit weighted geometric series. -/
noncomputable section
open Set
namespace ArithmeticTopology.UniversalDoubleZeroBound

/-- A value-one digit expansion with vanishing weighted derivative satisfies
the universal bound, for either sign of the real exterior parameter. -/
theorem real_double_zero_bound {x H : ℝ} (hx : 1 < |x|)
    {d : ℕ → ℝ} (hd : ∀ n, |d n| ≤ H)
    (hvalue : HasSum (fun n : ℕ => d n * (x⁻¹)^(n+1)) 1)
    (hweight : HasSum (fun n : ℕ => (n+1 : ℝ) * d n * (x⁻¹)^(n+1)) 0) :
    |x| ≤ 1 + Real.sqrt H := by
  have hx0 : 0 < |x| := by linarith
  have hr0 : 0 ≤ |x|⁻¹ := inv_nonneg.mpr hx0.le
  have hr1 : |x|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  have hrnorm : ‖|x|⁻¹‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hdiff : HasSum (fun n : ℕ => -(n : ℝ) * d n * (x⁻¹)^(n+1)) 1 := by
    convert hvalue.sub hweight using 1
    · ext n
      ring
    · norm_num
  have hgeom : HasSum (fun n : ℕ => H * (n : ℝ) * (|x|⁻¹)^(n+1))
      (H / (|x| - 1)^2) := by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one hrnorm).mul_right
      (H * |x|⁻¹) using 1
    · ext n
      rw [pow_succ]
      ring
    · have hden : |x| - 1 ≠ 0 := by linarith
      have hi : 1 - |x|⁻¹ ≠ 0 := by linarith
      field_simp [hx0.ne', hden, hi]
      simp only [← sq_abs x]
      ring
  have hle : 1 ≤ H / (|x|-1)^2 := by
    apply hasSum_le _ hdiff hgeom
    intro n
    calc
      -(n : ℝ) * d n * (x⁻¹)^(n+1) ≤ |-(n : ℝ) * d n * (x⁻¹)^(n+1)| := le_abs_self _
      _ = (n : ℝ) * |d n| * (|x|⁻¹)^(n+1) := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), abs_pow, abs_inv]
      _ ≤ (n : ℝ) * H * (|x|⁻¹)^(n+1) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hd n) (Nat.cast_nonneg n)) (pow_nonneg hr0 _)
      _ = H * (n : ℝ) * (|x|⁻¹)^(n+1) := by ring
  have hden : 0 < (|x|-1)^2 := sq_pos_of_pos (by linarith)
  have hsquare : (|x|-1)^2 ≤ H := by
    have ht := (le_div_iff₀ hden).mp hle
    simpa using ht
  have hroot := Real.le_sqrt_of_sq_le hsquare
  linarith

/-- Integer bounded digits are a direct instance of the real coefficient bound. -/
theorem integer_double_zero_bound {h : ℕ} {x : ℝ} (hx : 1 < |x|)
    {d : ℕ → ℤ} (hd : ∀ n, |d n| ≤ (h : ℤ))
    (hvalue : HasSum (fun n : ℕ => (d n : ℝ) * (x⁻¹)^(n+1)) 1)
    (hweight : HasSum (fun n : ℕ => (n+1 : ℝ) * (d n : ℝ) * (x⁻¹)^(n+1)) 0) :
    |x| ≤ 1 + Real.sqrt (h : ℝ) := by
  apply real_double_zero_bound hx (d := fun n : ℕ => (d n : ℝ)) _ hvalue hweight
  intro n
  change |(d n : ℝ)| ≤ (h : ℝ)
  exact_mod_cast hd n

/-- Actual exterior real points of the nonreal-root closure obey the universal
double-zero bound; no series or analytic witness is assumed. -/
theorem real_core_bound {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hx : 1 < |x|) (hcore : (x : ℂ) ∈ coreClosure (h : ℤ)) :
    |x| ≤ 1 + Real.sqrt (h : ℝ) := by
  obtain ⟨d, hd, hv, hw⟩ :=
    RealAccumulation.real_core_has_value_and_weighted_sums hh hx hcore
  exact integer_double_zero_bound hx hd hv hw

/-- Both real rays beyond the universal threshold miss the actual core. -/
theorem real_not_mem_core_of_bound_lt {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hx : 1 + Real.sqrt (h : ℝ) < |x|) :
    (x : ℂ) ∉ coreClosure (h : ℤ) := by
  intro hc
  have he : 1 < |x| := lt_of_le_of_lt (by linarith [Real.sqrt_nonneg (h : ℝ)]) hx
  exact (not_lt_of_ge (real_core_bound hh he hc)) hx

/-- The exterior real antenna points belong to the full root closure and lie
on its planar boundary, while remaining outside the nonreal core. -/
theorem real_antenna_mem_frontier {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hlower : 1 + Real.sqrt (h : ℝ) < |x|)
    (hupper : |x| ≤ (h : ℝ) + 1) :
    (x : ℂ) ∈ rootClosure (h : ℤ) ∧
      (x : ℂ) ∉ coreClosure (h : ℤ) ∧
      (x : ℂ) ∈ frontier (rootClosure (h : ℤ)) := by
  have he : 1 < |x| := lt_of_le_of_lt (by linarith [Real.sqrt_nonneg (h : ℝ)]) hlower
  have hr := (RealSlice.exterior_real_root_iff hh he).mpr hupper
  have hn := real_not_mem_core_of_bound_lt hh hlower
  refine ⟨hr, hn, ?_⟩
  rw [(show IsClosed (rootClosure (h : ℤ)) from isClosed_closure).frontier_eq]
  exact ⟨hr, fun hi => hn (GeometricInputs.interior_rootClosure_subset_core (h : ℤ) hi)⟩

/-- Reciprocal symmetry gives a whole-plane enclosure of the actual real
core, including parameters on and inside the unit circle. -/
theorem real_core_abs_bounds {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hcore : (x : ℂ) ∈ coreClosure (h : ℤ)) :
    (1 + Real.sqrt (h : ℝ))⁻¹ ≤ |x| ∧ |x| ≤ 1 + Real.sqrt (h : ℝ) := by
  have upper {y : ℝ} (hy : (y : ℂ) ∈ coreClosure (h : ℤ)) :
      |y| ≤ 1 + Real.sqrt (h : ℝ) := by
    by_cases he : 1 < |y|
    · exact real_core_bound hh he hy
    · have hy1 : |y| ≤ 1 := le_of_not_gt he
      linarith [Real.sqrt_nonneg (h : ℝ)]
  have hx0 : x ≠ 0 := by
    intro he
    subst x
    exact Classification.zero_not_mem_core (by positivity : (0 : ℤ) ≤ h) hcore
  have hpos : 0 < |x| := abs_pos.mpr hx0
  have hB : 0 < 1 + Real.sqrt (h : ℝ) := by positivity
  have hi : ((x⁻¹ : ℝ) : ℂ) ∈ coreClosure (h : ℤ) := by
    simpa using (coreClosure_inv_iff (h : ℤ) (x : ℂ)).mpr hcore
  have hui : |x|⁻¹ ≤ 1 + Real.sqrt (h : ℝ) := by simpa only [abs_inv] using upper hi
  exact ⟨(inv_le_comm₀ hpos hB).mp hui, upper hcore⟩

/-- The reciprocal real antennas also belong to the full-root boundary and
miss the actual core. Both signs and the inner endpoints are included. -/
theorem reciprocal_real_antenna_mem_frontier {h : ℕ} (hh : 1 ≤ h) {x : ℝ}
    (hlower : ((h : ℝ) + 1)⁻¹ ≤ |x|)
    (hupper : |x| < (1 + Real.sqrt (h : ℝ))⁻¹) :
    (x : ℂ) ∈ rootClosure (h : ℤ) ∧
      (x : ℂ) ∉ coreClosure (h : ℤ) ∧
      (x : ℂ) ∈ frontier (rootClosure (h : ℤ)) := by
  have hB : 0 < 1 + Real.sqrt (h : ℝ) := by positivity
  have hB1 : 1 ≤ 1 + Real.sqrt (h : ℝ) := by linarith [Real.sqrt_nonneg (h : ℝ)]
  have hxi : |x| ≤ 1 := hupper.le.trans ((inv_le_one₀ hB).mpr hB1)
  have hr : (x : ℂ) ∈ rootClosure (h : ℤ) := by
    apply (RealSlice.real_rootClosure_iff hh x).mpr
    exact Or.inr ⟨hlower, hxi.trans (by linarith [Nat.cast_nonneg (α := ℝ) h])⟩
  have hn : (x : ℂ) ∉ coreClosure (h : ℤ) := by
    intro hc
    exact (not_lt_of_ge (real_core_abs_bounds hh hc).1) hupper
  refine ⟨hr, hn, ?_⟩
  rw [(show IsClosed (rootClosure (h : ℤ)) from isClosed_closure).frontier_eq]
  exact ⟨hr, fun hi => hn (GeometricInputs.interior_rootClosure_subset_core (h : ℤ) hi)⟩

end ArithmeticTopology.UniversalDoubleZeroBound

#print axioms ArithmeticTopology.UniversalDoubleZeroBound.real_double_zero_bound
#print axioms ArithmeticTopology.UniversalDoubleZeroBound.integer_double_zero_bound
#print axioms ArithmeticTopology.UniversalDoubleZeroBound.real_core_bound
#print axioms ArithmeticTopology.UniversalDoubleZeroBound.real_not_mem_core_of_bound_lt
#print axioms ArithmeticTopology.UniversalDoubleZeroBound.real_antenna_mem_frontier
#print axioms ArithmeticTopology.UniversalDoubleZeroBound.real_core_abs_bounds
#print axioms ArithmeticTopology.UniversalDoubleZeroBound.reciprocal_real_antenna_mem_frontier
