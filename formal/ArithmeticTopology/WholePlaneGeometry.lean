import ArithmeticTopology.Annulus

noncomputable section
open Set
namespace ArithmeticTopology.WholePlaneGeometry

/-- Reciprocal gluing includes the unit circle and both sides of it. -/
theorem annulus_mem_rootClosure {h : ℕ} (hh : 1 ≤ h)
    {z : ℂ}
    (hlo : ((h : ℝ)+1)⁻¹ < ‖z‖^2) (hhi : ‖z‖^2 < (h : ℝ)+1) :
    z ∈ rootClosure (h : ℤ) := by
  have hhZ : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hext (c : ℂ) (hc : 1 < ‖c‖) (hb : ‖c‖^2 < (h : ℝ)+1) :
      c ∈ rootClosure (h : ℤ) :=
    MonicApproximation.monicRootClosure_subset_rootClosure (h : ℤ)
      ((MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits hhZ hc).mpr (Annulus.normalized_series_annulus hh c hc hb))
  rcases lt_trichotomy 1 ‖z‖ with hn | hn | hn
  · exact hext z hn hhi
  · exact GeometricInputs.unit_circle_subset_rootClosure hhZ hn.symm
  · have hH : 0 < (h : ℝ)+1 := by positivity
    have hnpos : 0 < ‖z‖ := by
      have hp := inv_pos.mpr hH
      nlinarith [norm_nonneg z]
    have hzi : 1 < ‖z⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ hnpos).mpr hn
    have hu : ‖z⁻¹‖^2 < (h : ℝ)+1 := by
      rw [norm_inv, inv_pow]
      exact (inv_lt_comm₀ hH (sq_pos_of_pos hnpos)).mp hlo
    exact (rootClosure_inv_iff (h : ℤ) z).mp (hext z⁻¹ hzi hu)

/-- The reciprocal open annulus lies in the actual core's planar interior,
not merely in its closure. No nonreal regularity theorem is used. -/
theorem annulus_mem_interior_core {h : ℕ} (hh : 1 ≤ h)
    {z : ℂ}
    (hlo : ((h : ℝ)+1)⁻¹ < ‖z‖^2) (hhi : ‖z‖^2 < (h : ℝ)+1) :
    z ∈ interior (coreClosure (h : ℤ)) := by
  let A : Set ℂ := {w | ((h : ℝ)+1)⁻¹ < ‖w‖^2 ∧ ‖w‖^2 < (h : ℝ)+1}
  have hA : IsOpen A :=
    (isOpen_lt continuous_const (continuous_norm.pow 2)).inter
      (isOpen_lt (continuous_norm.pow 2) continuous_const)
  have hsub : A ⊆ rootClosure (h : ℤ) := fun w hw =>
    annulus_mem_rootClosure hh hw.1 hw.2
  rw [← GeometricInputs.interior_rootClosure_eq_interior_core]
  exact interior_maximal hsub hA ⟨hlo,hhi⟩

/-- In particular, both real unit-circle endpoints are interior core points. -/
theorem unit_circle_mem_interior_core {h : ℕ} (hh : 1 ≤ h)
    {z : ℂ} (hz : ‖z‖=1) :
    z ∈ interior (coreClosure (h : ℤ)) := by
  have hH : 1 < (h : ℝ)+1 := by exact_mod_cast (show 1 < h+1 by omega)
  apply annulus_mem_interior_core hh
  · simpa [hz] using inv_lt_one_of_one_lt₀ hH
  · simpa [hz] using hH

/-- The unrestricted exterior root closure is the connectedness locus of
its actual consecutive-digit IFS. -/
theorem exterior_rootClosure_iff_connected_attractor {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) :
    c ∈ rootClosure (h : ℤ) ↔ IsConnected (ActualAttractor.attractor h c⁻¹) := by
  rw [← Annulus.whole_plane_monicRootClosure_eq hh]
  exact ActualAttractor.exterior_monicRootClosure_iff_connected_attractor hh hc

end ArithmeticTopology.WholePlaneGeometry

#print axioms ArithmeticTopology.WholePlaneGeometry.annulus_mem_rootClosure
#print axioms ArithmeticTopology.WholePlaneGeometry.annulus_mem_interior_core
#print axioms ArithmeticTopology.WholePlaneGeometry.unit_circle_mem_interior_core

#print axioms ArithmeticTopology.WholePlaneGeometry.exterior_rootClosure_iff_connected_attractor
