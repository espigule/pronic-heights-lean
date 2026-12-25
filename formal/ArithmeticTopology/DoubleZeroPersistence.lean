import ArithmeticTopology.NonrealPerturbation
import ArithmeticTopology.CountableObstruction
import ArithmeticTopology.RealAccumulation

/-! The actual countable obstruction and interval persistence theorem for
bounded-height integer-digit series and the nonreal polynomial-root core. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.DoubleZeroPersistence

/-- Positive real double zeros of the actual bounded integer-digit series. -/
def doubleZeroParameters (h : ℕ) : Set ℝ :=
  {r | 0 < r ∧ r < 1 ∧ ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
    RootSeries.integerDigitFunction d (r : ℂ) = 0 ∧
    HasDerivAt (RootSeries.integerDigitFunction d) 0 (r : ℂ)}

/-- The active set in the paper's reciprocal parameter coordinate. -/
def activeParameters (h : ℕ) : Set ℝ :=
  {r | 0 < r ∧ r < 1 ∧ (r : ℂ)⁻¹ ∈ coreClosure (h : ℤ)}

/-- Nonreal zeros of actual bounded integer-digit series in the open disk. -/
def nonrealSeriesZeros (h : ℕ) : Set ℂ :=
  {z | ‖z‖ < 1 ∧ z.im ≠ 0 ∧ ∃ d : ℕ → ℤ,
    (∀ n, |d n| ≤ (h : ℤ)) ∧ RootSeries.integerDigitFunction d z = 0}

/-- Reciprocal invariance identifies the active set with the inner real core. -/
theorem active_iff_inner_core (h : ℕ) (r : ℝ) :
    r ∈ activeParameters h ↔ 0 < r ∧ r < 1 ∧ (r : ℂ) ∈ coreClosure (h : ℤ) := by
  simp only [activeParameters,mem_setOf_eq,coreClosure_inv_iff]

/-- Every nonreal restricted-series zero belongs to the actual polynomial
root core by the proved root-series approximation theorem. -/
theorem nonreal_series_zeros_subset_core {h : ℕ} (hh : 1 ≤ h) :
    nonrealSeriesZeros h ⊆ coreClosure (h : ℤ) := by
  rintro z ⟨hzn,hzi,d,hd,hzero⟩
  exact GeometricInputs.nonreal_rootClosure_mem_core
    (RootSeries.bounded_integer_series_zero_mem_rootClosure
      (by exact_mod_cast hh) d hd hzn hzero) hzi

/-- Inside the punctured unit disk, the actual core is precisely the closure
of the nonreal restricted-series zero locus. -/
theorem inner_core_iff_mem_closure_nonreal_series_zeros {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc0 : 0 < ‖c‖) (hc1 : ‖c‖ < 1) :
    c ∈ coreClosure (h : ℤ) ↔ c ∈ closure (nonrealSeriesZeros h) := by
  constructor
  · intro hcore
    let U : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ < 1}
    have hU : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hlocal : c ∈ closure (nonrealRootSet (h : ℤ) ∩ U) :=
      hU.closure_inter ⟨hcore,hc0,hc1⟩
    apply closure_mono _ hlocal
    rintro z ⟨hz,hzU⟩
    have hi : 1 < ‖z⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hzU.1).mpr hzU.2
    have hroot : z⁻¹ ∈ rootClosure (h : ℤ) :=
      (rootClosure_inv_iff (h : ℤ) z).mpr (subset_closure hz.1)
    obtain ⟨d,hd,hs⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hh hi).mp hroot
    simp only [inv_inv] at hs
    refine ⟨hzU.2,hz.2,d,hd,?_⟩
    simp only [RootSeries.integerDigitFunction,hs.tsum_eq,sub_self]
  · intro hc
    exact closure_minimal (nonreal_series_zeros_subset_core hh) isClosed_closure hc

/-- The paper's reciprocal active set is exactly the set of real limits of
nonreal restricted-series zeros in the open unit interval. -/
theorem active_iff_nonreal_series_limit {h : ℕ} (hh : 1 ≤ h) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    r ∈ activeParameters h ↔ (r : ℂ) ∈ closure (nonrealSeriesZeros h) := by
  have hn0 : 0 < ‖(r : ℂ)‖ := by simpa [Real.norm_eq_abs,abs_of_pos hr0] using hr0
  have hn1 : ‖(r : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos hr0] using hr1
  rw [active_iff_inner_core, inner_core_iff_mem_closure_nonreal_series_zeros hh hn0 hn1]
  simp only [hr0,hr1,true_and]

/-- An inactive real double zero forces an actual eventually constant tail
in each chosen bounded integer-digit witness. -/
theorem inactive_witness_eventually_constant {h : ℤ} (hh : 1 ≤ h)
    {d : ℕ → ℤ} (hd : ∀ n, |d n| ≤ h) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hz : RootSeries.integerDigitFunction d (r : ℂ) = 0)
    (hder : HasDerivAt (RootSeries.integerDigitFunction d) 0 (r : ℂ))
    (hinactive : (r : ℂ) ∉ coreClosure h) :
    ∃ N a, ∀ n, N ≤ n → d n = a := by
  obtain ⟨ε,hε,hpert⟩ := NonrealPerturbation.exists_sign_eventually_nonreal_zeros
    (RootSeries.integerDigitFunction_differentiableOn d hd)
    (by simp [RootSeries.integerDigitFunction_zero]) hr0 hr1 hz hder
  have hcompl : (coreClosure h)ᶜ ∈ 𝓝 (r : ℂ) :=
    (show IsClosed (coreClosure h) from isClosed_closure).isOpen_compl.mem_nhds hinactive
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hcompl
  have hblocked : ∀ᶠ N in atTop, ¬ |d (N-1)+(-ε)| ≤ h := by
    filter_upwards [hpert δ hδ, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    intro hadm
    obtain ⟨z,hzn,hzi,hzd,hzero⟩ := hN
    let d' : ℕ → ℤ := Function.update d (N-1) (d (N-1)+(-ε))
    have hdb : ∀ n, |d' n| ≤ h := PerturbationScaling.update_digit_bound hd (N-1) hadm
    have hF : RootSeries.integerDigitFunction d' z = 0 := by
      rw [PerturbationScaling.integer_digit_function_update hd (N-1) (-ε) hzn]
      rw [show N-1+1=N by omega]
      simpa only [Int.cast_neg,neg_mul,sub_neg_eq_add] using hzero
    have hrz := RootSeries.bounded_integer_series_zero_mem_rootClosure hh d' hdb hzn hF
    have hcore := GeometricInputs.nonreal_rootClosure_mem_core hrz hzi
    exact hball hzd hcore
  obtain ⟨N,hN⟩ := eventually_atTop.mp hblocked
  have hsign : -ε=1 ∨ -ε=-1 := by
    rcases hε with rfl | rfl <;> norm_num
  refine ⟨N,(-ε)*h,?_⟩
  intro n hn
  have hb : ¬ |d n+(-ε)| ≤ h := by
    simpa only [Nat.add_sub_cancel] using hN (n+1) (by omega)
  exact CountableObstruction.blocked_unit_perturbation (hd n) hsign hb

/-- The actual active set satisfies the necessary double-zero obstruction. -/
theorem active_subset_double_zero {h : ℕ} (hh : 1 ≤ h) :
    activeParameters h ⊆ doubleZeroParameters h := by
  rintro r ⟨hr0,hr1,hcore⟩
  have hx : 1 < |r⁻¹| := by rw [abs_inv,abs_of_pos hr0]; exact (one_lt_inv₀ hr0).mpr hr1
  have hc : ((r⁻¹ : ℝ) : ℂ) ∈ coreClosure (h : ℤ) := by simpa using hcore
  obtain ⟨d,hd,hv,hder⟩ := RealAccumulation.real_core_has_double_zero hh hx hc
  exact ⟨hr0,hr1,d,hd,by simpa using hv,by simpa using hder⟩

/-- The exceptional double-zero parameters outside the actual active set
form a countable set, with the analytic perturbation step proved. -/
theorem inactive_double_zeros_countable {h : ℕ} (hh : 1 ≤ h) :
    (doubleZeroParameters h \ activeParameters h).Countable := by
  have hc := (CountableObstruction.constant_tail_disk_zeros_countable (h : ℤ)).preimage
    Complex.ofReal_injective
  apply hc.mono
  rintro r ⟨⟨hr0,hr1,d,hd,hzero,hder⟩,hinactive⟩
  have hn : (r : ℂ) ∉ coreClosure (h : ℤ) := by
    intro hcore
    exact hinactive ((active_iff_inner_core h r).mpr ⟨hr0,hr1,hcore⟩)
  have ht := inactive_witness_eventually_constant (by exact_mod_cast hh) hd hr0 hr1 hzero hder hn
  refine ⟨?_,d,hd,ht,hzero⟩
  simpa [Real.norm_eq_abs,abs_of_pos hr0] using hr1

/-- Every nondegenerate double-zero interval is active, including any
endpoint that lies strictly between zero and one. -/
theorem double_zero_interval_subset_active {h : ℕ} (hh : 1 ≤ h) {a b : ℝ}
    (hab : a < b) (hinterval : Ioo a b ⊆ doubleZeroParameters h) :
    Icc a b ∩ Ioo (0 : ℝ) 1 ⊆ activeParameters h := by
  let C : Set ℝ := {r | (r : ℂ) ∈ coreClosure (h : ℤ)}
  have hC : IsClosed C :=
    (show IsClosed (coreClosure (h : ℤ)) from isClosed_closure).preimage Complex.continuous_ofReal
  have he : (Ioo a b \ C).Countable := (inactive_double_zeros_countable hh).mono (by
    intro r hr
    refine ⟨hinterval hr.1,?_⟩
    intro ha
    exact hr.2 ((active_iff_inner_core h r).mp ha).2.2)
  have hc := CountableObstruction.closed_contains_interval_of_countable_exceptions hC hab he
  intro r hr
  exact (active_iff_inner_core h r).mpr ⟨hr.2.1,hr.2.2,hc hr.1⟩

end ArithmeticTopology.DoubleZeroPersistence

#print axioms ArithmeticTopology.DoubleZeroPersistence.active_iff_inner_core
#print axioms ArithmeticTopology.DoubleZeroPersistence.nonreal_series_zeros_subset_core
#print axioms ArithmeticTopology.DoubleZeroPersistence.inner_core_iff_mem_closure_nonreal_series_zeros
#print axioms ArithmeticTopology.DoubleZeroPersistence.active_iff_nonreal_series_limit
#print axioms ArithmeticTopology.DoubleZeroPersistence.inactive_witness_eventually_constant
#print axioms ArithmeticTopology.DoubleZeroPersistence.active_subset_double_zero
#print axioms ArithmeticTopology.DoubleZeroPersistence.inactive_double_zeros_countable
#print axioms ArithmeticTopology.DoubleZeroPersistence.double_zero_interval_subset_active
