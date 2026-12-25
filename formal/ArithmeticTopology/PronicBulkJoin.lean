import ArithmeticTopology.PronicBulk

/-! Joining the proved pronic bulk capture to the full annular interior. -/
noncomputable section
open Set
namespace ArithmeticTopology.PronicBulkJoin
open PronicBulk

/-- The annulus and the two-digit bulk capture meet without an endpoint gap. -/
theorem one_to_bulk_mem_interior_core {q : ℕ} (hq : 3≤q) {x : ℝ}
    (hx : 1<x) (hu : x≤(q:ℝ)-1/(q:ℝ)) :
    (x:ℂ) ∈ interior (coreClosure (height q:ℤ)) := by
  by_cases hl : Real.sqrt ((height q:ℝ)+1)≤x
  · exact bulk_mem_interior_core hq hl hu
  · have hx0 : 0<x := by linarith
    have hh : 1≤height q := by
      unfold height
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hnorm : ‖(x:ℂ)‖=x := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx0]
    apply WholePlaneGeometry.annulus_mem_interior_core hh
    · rw [hnorm]
      have hinv : ((height q:ℝ)+1)⁻¹≤1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (height q)])
      nlinarith
    · rw [hnorm]
      have hs0 := Real.sqrt_nonneg ((height q:ℝ)+1)
      have hs := Real.sq_sqrt (show 0≤(height q:ℝ)+1 by positivity)
      have hlt := lt_of_not_ge hl
      nlinarith

/-- Every positive exterior point through the bulk endpoint belongs to the
actual core; the unit-circle endpoint is included. -/
theorem closed_one_to_bulk_mem_core {q : ℕ} (hq : 3≤q) {x : ℝ}
    (hx : 1≤x) (hu : x≤(q:ℝ)-1/(q:ℝ)) :
    (x:ℂ) ∈ coreClosure (height q:ℤ) := by
  rcases eq_or_lt_of_le hx with he | he
  · subst x
    have hh : (1:ℤ)≤height q := by
      have hhN : 1≤height q := by
        unfold height
        exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      exact_mod_cast hhN
    exact GeometricInputs.unit_circle_subset_coreClosure hh (by simp)
  · exact interior_subset (one_to_bulk_mem_interior_core hq he hu)

end ArithmeticTopology.PronicBulkJoin
#print axioms ArithmeticTopology.PronicBulkJoin.one_to_bulk_mem_interior_core
#print axioms ArithmeticTopology.PronicBulkJoin.closed_one_to_bulk_mem_core
