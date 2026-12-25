import ArithmeticTopology.ReciprocalRoots
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual geometric facts about the bounded-height root closures

These theorems use the actual integer polynomial root families.  They do not
instantiate the unresolved analytic connected-exterior or separator inputs.
-/
noncomputable section
open Polynomial Set
open scoped Topology
namespace ArithmeticTopology.GeometricInputs

/-- Every root of unity has an explicit height-one polynomial witness. -/
theorem root_of_unity_mem_rootSet {h : ℤ} (hh : 1 ≤ h) {n : ℕ} (hn : 0 < n)
    {z : ℂ} (hz : z ^ n = 1) : z ∈ rootSet h := by
  refine ⟨X ^ n - C 1, Polynomial.X_pow_sub_C_ne_zero hn 1, ?_, ?_⟩
  · intro k
    by_cases hk0 : k = 0
    · subst k
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, hn.ne', Ne.symm hn.ne', hh]
    by_cases hkn : k = n
    · subst k
      simpa [Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_one, hn.ne'] using hh
    · simp [Polynomial.coeff_X_pow, Polynomial.coeff_C, Polynomial.coeff_one, hk0, hkn]
      omega
  · simpa using sub_eq_zero.mpr hz

/-- A continuous parametrization of the full unit circle by normalized angles. -/
def unitParam (t : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)

/-- Every rational parameter in the parametrization is a root of unity. -/
theorem unitParam_rat_pow (q : ℚ) : unitParam (q : ℝ) ^ q.den = 1 := by
  unfold unitParam
  push_cast
  rw [← Complex.exp_nat_mul]
  have hden : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have heq : (q.den : ℂ) * (2 * (Real.pi : ℂ) * (q : ℂ) * Complex.I) =
      (q.num : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [Rat.cast_def]
    field_simp
    ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I q.num

/-- Rational angles and closedness put the entire parametrized circle in the
actual closure of height-h polynomial roots. -/
theorem unitParam_mem_rootClosure {h : ℤ} (hh : 1 ≤ h) (t : ℝ) :
    unitParam t ∈ rootClosure h := by
  have hcont : Continuous unitParam := by unfold unitParam; fun_prop
  have hclosed : IsClosed {t : ℝ | unitParam t ∈ rootClosure h} :=
    isClosed_closure.preimage hcont
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | unitParam t ∈ rootClosure h} := by
    rintro _ ⟨q, rfl⟩
    exact subset_closure (root_of_unity_mem_rootSet hh q.den_pos (unitParam_rat_pow q))
  exact closure_minimal hsub hclosed (Rat.denseRange_cast t)

/-- Every point of the unit circle belongs to the actual root closure, at every
positive coefficient height. -/
theorem unit_circle_subset_rootClosure {h : ℤ} (hh : 1 ≤ h) {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ rootClosure h := by
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff z).mp hz
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : unitParam (t / (2 * Real.pi)) = z := by
    rw [unitParam, ← ht]
    congr 1
    push_cast
    field_simp
  rw [← hp]
  exact unitParam_mem_rootClosure hh _

/-- Localization away from the real axis turns full-root closure membership
into non-real-root closure membership. -/
theorem nonreal_rootClosure_mem_core {h : ℤ} {z : ℂ}
    (hz : z ∈ rootClosure h) (him : z.im ≠ 0) : z ∈ coreClosure h := by
  have ho : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne.preimage Complex.continuous_im
  exact ho.closure_inter ⟨hz, him⟩

/-- The circle is connected using the explicit, continuous, surjective angle map. -/
theorem circle_connectedSpace : ConnectedSpace Circle := by
  have hs : Function.Surjective Circle.exp := fun z => ⟨Complex.arg z, Circle.exp_arg z⟩
  exact hs.connectedSpace Circle.exp.continuous

/-- The negative real endpoint as an element of the multiplicative circle. -/
def negativeUnit : Circle := ⟨-1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- The circle has two distinct points. -/
theorem circle_nontrivial : Nontrivial Circle := by
  refine ⟨⟨1, negativeUnit, ?_⟩⟩
  intro he
  have hec := congrArg (fun c : Circle => (c : ℂ)) he
  change (1 : ℂ) = -1 at hec
  norm_num at hec

/-- A real point of the unit circle is exactly one of its two real endpoints. -/
theorem circle_real_eq_one_or_neg_one {z : Circle} (hz : (z : ℂ).im = 0) :
    z = 1 ∨ z = negativeUnit := by
  have hs : (z : ℂ).re ^ 2 = 1 := by
    have hn := Circle.normSq_coe z
    simpa [Complex.normSq_apply, hz, pow_two] using hn
  have hre : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := (sq_eq_one_iff).mp hs
  rcases hre with hp | hm
  · left
    apply Circle.ext
    apply Complex.ext <;> simp [hp, hz]
  · right
    apply Circle.ext
    apply Complex.ext <;> simp [negativeUnit, hm, hz]

/-- Full unit-circle inclusion in the actual non-real-root closure, including
both real endpoints. It follows from density of non-real circle points. -/
theorem unit_circle_subset_coreClosure {h : ℤ} (hh : 1 ≤ h) {z : ℂ} (hz : ‖z‖ = 1) :
    z ∈ coreClosure h := by
  letI : ConnectedSpace Circle := circle_connectedSpace
  letI : Nontrivial Circle := circle_nontrivial
  have hclosed : IsClosed {c : Circle | (c : ℂ) ∈ coreClosure h} :=
    isClosed_closure.preimage continuous_subtype_val
  have hd : Dense ((Set.univ : Set Circle) \ {1, negativeUnit}) :=
    dense_univ.diff_finite (Set.toFinite _)
  have hsub : (Set.univ : Set Circle) \ {1, negativeUnit} ⊆ {c : Circle | (c : ℂ) ∈ coreClosure h} := by
    intro c hc
    apply nonreal_rootClosure_mem_core (unit_circle_subset_rootClosure hh (Circle.norm_coe c))
    intro him
    rcases circle_real_eq_one_or_neg_one him with he | he
    · exact hc.2 (by simp [he])
    · exact hc.2 (by simp [he])
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  exact closure_minimal hsub hclosed (hd c)


/-- The full unit circle is connected as a subset of the complex plane. -/
theorem unit_circle_isConnected : IsConnected {z : ℂ | ‖z‖ = 1} := by
  letI : ConnectedSpace Circle := circle_connectedSpace
  have hc : IsConnected (Set.range ((↑) : Circle → ℂ)) :=
    isConnected_range (α := Circle) (show Continuous ((↑) : Circle → ℂ) from continuous_subtype_val)
  have heq : Set.range ((↑) : Circle → ℂ) = {z : ℂ | ‖z‖ = 1} := by
    ext z
    constructor
    · rintro ⟨c, rfl⟩
      exact Circle.norm_coe c
    · intro hz
      exact ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz⟩, rfl⟩
  rwa [heq] at hc

/-- Every point of the unit circle belongs to the same actual core component.
The distinguished component is based at 1, which is included by closure. -/
theorem unit_circle_subset_central_component {h : ℤ} (hh : 1 ≤ h) :
    {z : ℂ | ‖z‖ = 1} ⊆ connectedComponentIn (coreClosure h) (1 : ℂ) := by
  apply unit_circle_isConnected.isPreconnected.subset_connectedComponentIn
  · simp
  · intro z hz
    exact unit_circle_subset_coreClosure hh hz

/-- The distinguished central component is nonempty and connected for every
height, independently of the main classification. -/
theorem central_component_isConnected {h : ℤ} (hh : 1 ≤ h) :
    IsConnected (connectedComponentIn (coreClosure h) (1 : ℂ)) := by
  apply isConnected_connectedComponentIn_iff.mpr
  exact unit_circle_subset_coreClosure hh (by simp)


/-- Non-real complex numbers are dense, as the inverse image of the dense
punctured real line under the open imaginary-part map. -/
theorem nonreal_dense : Dense {z : ℂ | z.im ≠ 0} := by
  exact (dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im

/-- Every planar interior point of the actual full root closure belongs to
the actual non-real core. This does not assume non-real regularity. -/
theorem interior_rootClosure_subset_core (h : ℤ) :
    interior (rootClosure h) ⊆ coreClosure h := by
  have hsub : interior (rootClosure h) ∩ {z : ℂ | z.im ≠ 0} ⊆ coreClosure h := by
    rintro z ⟨hz, him⟩
    exact nonreal_rootClosure_mem_core (interior_subset hz) him
  exact (nonreal_dense.open_subset_closure_inter isOpen_interior).trans
    (closure_minimal hsub isClosed_closure)

/-- The closure of the planar interior is contained in the actual core. -/
theorem closure_interior_rootClosure_subset_core (h : ℤ) :
    closure (interior (rootClosure h)) ⊆ coreClosure h :=
  closure_minimal (interior_rootClosure_subset_core h) isClosed_closure

/-- The actual core is a subset of the actual full root closure. -/
theorem core_subset_rootClosure (h : ℤ) : coreClosure h ⊆ rootClosure h :=
  closure_mono (fun _ hz => hz.1)

/-- The full root closure and the non-real core have exactly the same planar
interior, without any additional analytic hypotheses. -/
theorem interior_rootClosure_eq_interior_core (h : ℤ) :
    interior (rootClosure h) = interior (coreClosure h) := by
  apply Set.Subset.antisymm
  · exact interior_maximal (interior_rootClosure_subset_core h) isOpen_interior
  · exact interior_mono (core_subset_rootClosure h)

end ArithmeticTopology.GeometricInputs

#print axioms ArithmeticTopology.GeometricInputs.root_of_unity_mem_rootSet
#print axioms ArithmeticTopology.GeometricInputs.unitParam_rat_pow
#print axioms ArithmeticTopology.GeometricInputs.unitParam_mem_rootClosure
#print axioms ArithmeticTopology.GeometricInputs.unit_circle_subset_rootClosure
#print axioms ArithmeticTopology.GeometricInputs.nonreal_rootClosure_mem_core
#print axioms ArithmeticTopology.GeometricInputs.circle_connectedSpace
#print axioms ArithmeticTopology.GeometricInputs.circle_nontrivial
#print axioms ArithmeticTopology.GeometricInputs.circle_real_eq_one_or_neg_one
#print axioms ArithmeticTopology.GeometricInputs.unit_circle_subset_coreClosure
#print axioms ArithmeticTopology.GeometricInputs.unit_circle_isConnected
#print axioms ArithmeticTopology.GeometricInputs.unit_circle_subset_central_component
#print axioms ArithmeticTopology.GeometricInputs.central_component_isConnected
#print axioms ArithmeticTopology.GeometricInputs.nonreal_dense
#print axioms ArithmeticTopology.GeometricInputs.interior_rootClosure_subset_core
#print axioms ArithmeticTopology.GeometricInputs.closure_interior_rootClosure_subset_core
#print axioms ArithmeticTopology.GeometricInputs.core_subset_rootClosure
#print axioms ArithmeticTopology.GeometricInputs.interior_rootClosure_eq_interior_core
