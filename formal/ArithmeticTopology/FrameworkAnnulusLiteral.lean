import ArithmeticTopology.WholePlaneGeometry

noncomputable section
open Set

namespace ArithmeticTopology.FrameworkAnnulusLiteral

/-- The annulus is interior even after restricting the root locus to the open exterior. -/
theorem exterior_annulus_interior {h : ℕ} (hh : 1 ≤ h) {z : ℂ}
    (hout : 1 < ‖z‖) (hupper : ‖z‖ < Real.sqrt ((h : ℝ) + 1)) :
    z ∈ interior (rootClosure (h : ℤ) ∩ {w : ℂ | 1 < ‖w‖}) := by
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hh)
  have hinv : ((h : ℝ) + 1)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr (by linarith)
  have hlo : ((h : ℝ) + 1)⁻¹ < ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]
  have hsqrt := Real.sq_sqrt (show 0 ≤ (h : ℝ) + 1 by positivity)
  have hhi : ‖z‖ ^ 2 < (h : ℝ) + 1 := by
    have hs := (sq_lt_sq₀ (norm_nonneg z) (Real.sqrt_nonneg _)).mpr hupper
    linarith
  have hc := WholePlaneGeometry.annulus_mem_interior_core hh hlo hhi
  rw [interior_inter]
  refine ⟨interior_mono (GeometricInputs.core_subset_rootClosure _) hc, ?_⟩
  have ho : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  rwa [ho.interior_eq]

end ArithmeticTopology.FrameworkAnnulusLiteral

#print axioms ArithmeticTopology.FrameworkAnnulusLiteral.exterior_annulus_interior
