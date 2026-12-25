import ArithmeticTopology.MonicApproximation
import ArithmeticTopology.GeometricInputs

/-!
# Monic approximation on the closed unit disk

Roots of unity have monic height-one witnesses. Density supplies the entire
unit circle in both genuine monic closures, including the real endpoints.
Together with open-disk approximation this proves closed-disk equality.
No exterior nonmonic reduction or annulus theorem is assumed or concluded.
-/

noncomputable section
open Polynomial Set Metric
open scoped Topology

namespace ArithmeticTopology.MonicBoundary
open MonicApproximation GeometricInputs

/-- Closed subsets containing all roots of unity contain the full circle. -/
theorem unit_circle_subset_of_roots_of_unity {S : Set ℂ} (hS : IsClosed S)
    (hroots : ∀ n : ℕ, 0 < n → ∀ z : ℂ, z ^ n = 1 → z ∈ S)
    {z : ℂ} (hz : ‖z‖ = 1) : z ∈ S := by
  have hcont : Continuous unitParam := by unfold unitParam; fun_prop
  have hclosed : IsClosed {t : ℝ | unitParam t ∈ S} := hS.preimage hcont
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ {t : ℝ | unitParam t ∈ S} := by
    rintro _ ⟨q, rfl⟩
    exact hroots q.den q.den_pos _ (unitParam_rat_pow q)
  have hall (t : ℝ) : unitParam t ∈ S :=
    closure_minimal hsub hclosed (Rat.denseRange_cast t)
  obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff z).mp hz
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : unitParam (t / (2 * Real.pi)) = z := by
    rw [unitParam, ← ht]
    congr 1
    push_cast
    field_simp
  rw [← hp]
  exact hall _

/-- The explicit monic polynomial X^n-1 supplies every root of unity. -/
theorem root_of_unity_mem_monicRootSet {h : ℤ} (hh : 1 ≤ h) {n : ℕ} (hn : 0 < n)
    {z : ℂ} (hz : z ^ n = 1) : z ∈ monicRootSet h := by
  refine ⟨X ^ n - C 1, monic_X_pow_sub_C 1 hn.ne', ?_, ?_⟩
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

/-- Full circle inclusion uses actual monic witnesses and closure. -/
theorem unit_circle_subset_monicRootClosure {h : ℤ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ = 1) : z ∈ monicRootClosure h := by
  apply unit_circle_subset_of_roots_of_unity isClosed_closure ?_ hz
  intro n hn w hw
  exact subset_closure (root_of_unity_mem_monicRootSet hh hn hw)

/-- Nonreal circle points are dense, so both real endpoints also belong to
the closure of actual nonreal monic polynomial roots. -/
theorem unit_circle_subset_monicCoreClosure {h : ℤ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖ = 1) : z ∈ monicCoreClosure h := by
  letI : ConnectedSpace Circle := circle_connectedSpace
  letI : Nontrivial Circle := circle_nontrivial
  have hclosed : IsClosed {c : Circle | (c : ℂ) ∈ monicCoreClosure h} :=
    isClosed_closure.preimage continuous_subtype_val
  have hd : Dense ((Set.univ : Set Circle) \ {1, negativeUnit}) :=
    dense_univ.diff_finite (Set.toFinite _)
  have hsub : (Set.univ : Set Circle) \ {1, negativeUnit} ⊆
      {c : Circle | (c : ℂ) ∈ monicCoreClosure h} := by
    intro c hc
    apply nonreal_monicRootClosure_mem_monicCoreClosure
      (unit_circle_subset_monicRootClosure hh (Circle.norm_coe c))
    intro him
    rcases circle_real_eq_one_or_neg_one him with he | he
    · exact hc.2 (by simp [he])
    · exact hc.2 (by simp [he])
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  exact closure_minimal hsub hclosed (hd c)

/-- Monic and unrestricted full root closures agree on the closed unit disk. -/
theorem monic_rootClosure_eq_closedDisk {h : ℤ} (hh : 1 ≤ h) :
    monicRootClosure h ∩ closedBall (0 : ℂ) 1 =
      rootClosure h ∩ closedBall (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨monicRootClosure_subset_rootClosure h hz, hd⟩
  · rintro ⟨hz, hd⟩
    refine ⟨?_, hd⟩
    have hn : ‖z‖ ≤ 1 := by simpa using hd
    rcases hn.lt_or_eq with hlt | heq
    · exact rootClosure_inside_mem_monicRootClosure hh hlt hz
    · exact unit_circle_subset_monicRootClosure hh heq

/-- The same equality holds for closures of nonreal roots, including real
limit points on and inside the circle. -/
theorem monic_coreClosure_eq_closedDisk {h : ℤ} (hh : 1 ≤ h) :
    monicCoreClosure h ∩ closedBall (0 : ℂ) 1 =
      coreClosure h ∩ closedBall (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro ⟨hz, hd⟩
    exact ⟨monicCoreClosure_subset_coreClosure h hz, hd⟩
  · rintro ⟨hz, hd⟩
    refine ⟨?_, hd⟩
    have hn : ‖z‖ ≤ 1 := by simpa using hd
    rcases hn.lt_or_eq with hlt | heq
    · exact coreClosure_inside_mem_monicCoreClosure hh hlt hz
    · exact unit_circle_subset_monicCoreClosure hh heq

end ArithmeticTopology.MonicBoundary

#print axioms ArithmeticTopology.MonicBoundary.unit_circle_subset_of_roots_of_unity
#print axioms ArithmeticTopology.MonicBoundary.root_of_unity_mem_monicRootSet
#print axioms ArithmeticTopology.MonicBoundary.unit_circle_subset_monicRootClosure
#print axioms ArithmeticTopology.MonicBoundary.unit_circle_subset_monicCoreClosure
#print axioms ArithmeticTopology.MonicBoundary.monic_rootClosure_eq_closedDisk
#print axioms ArithmeticTopology.MonicBoundary.monic_coreClosure_eq_closedDisk
