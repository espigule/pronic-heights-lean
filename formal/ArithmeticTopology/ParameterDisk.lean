import ArithmeticTopology.CompactDiskConnected
import ArithmeticTopology.AntennaRetraction
import ArithmeticTopology.RealSlice
import ArithmeticTopology.Annulus

/-! The compact inner parameter locus and its actual reciprocal exterior. -/
noncomputable section
open Set Metric
namespace ArithmeticTopology.ParameterDisk
open CoefficientAddresses

def diskRoots (h : ℕ) : Set ℂ :=
  {z | z ∈ rootClosure (h:ℤ) ∧ ((h:ℝ)+1)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem diskRoots_isCompact (h : ℕ) : IsCompact (diskRoots h) := by
  have hc : IsClosed (diskRoots h) := isClosed_closure.inter
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset hc
  intro z hz
  simpa using hz.2.2

theorem diskRoots_nonzero {h : ℕ} {z : ℂ} (hz : z ∈ diskRoots h) : z ≠ 0 := by
  have hl : 0 < ((h:ℝ)+1)⁻¹ := inv_pos.mpr (by positivity)
  exact norm_pos_iff.mp (hl.trans_le hz.2.1)

theorem unit_circle_subset_diskRoots {h : ℕ} (hh : 1 ≤ h) :
    {z : ℂ | ‖z‖=1} ⊆ diskRoots h := by
  intro z hz
  refine ⟨GeometricInputs.unit_circle_subset_rootClosure (by exact_mod_cast hh) hz,?_,hz.le⟩
  rw [hz]
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) h])

/-- Every point of the actual compact root locus strictly inside the disk
is exactly a zero of one actual finite-alphabet address series. -/
theorem diskRoots_iff_address_zero {h : ℕ} (hh : 1 ≤ h) {z : ℂ} (hz : ‖z‖ < 1) :
    z ∈ diskRoots h ↔ ∃ a : Address h, F h a z=0 := by
  have hhZ : (1:ℤ) ≤ h := by exact_mod_cast hh
  constructor
  · intro hs
    have hz0 := diskRoots_nonzero hs
    have hzi : 1 < ‖z⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz
    have hi : z⁻¹ ∈ MonicApproximation.monicRootClosure (h:ℤ) := by
      rw [Annulus.whole_plane_monicRootClosure_eq hh]
      exact (rootClosure_inv_iff (h:ℤ) z).mpr hs.1
    obtain ⟨d,hd,hf⟩ :=
      (MonicRootSeries.exterior_monicRootClosure_iff_normalized_series_zero hhZ hzi).mp hi
    obtain ⟨a,ha⟩ := exists_address h d hd
    refine ⟨a,?_⟩
    simpa only [F,ha,inv_inv] using hf
  · rintro ⟨a,hf⟩
    have hz0 : z ≠ 0 := by
      intro he
      subst z
      simp [F,RootSeries.integerDigitFunction_zero] at hf
    have hr := RootSeries.bounded_integer_series_zero_mem_rootClosure hhZ
      (digits h a) (digits_bound h a) hz hf
    refine ⟨hr,?_,hz.le⟩
    simpa only [Int.cast_natCast] using
      RealSlice.rootClosure_norm_lower (by omega : (0:ℤ)≤h) hr hz0

/-- Inversion identifies the compact disk locus with the actual closed
exterior parameter locus, including the complete unit circle. -/
theorem inverse_diskRoots {h : ℕ} :
    (fun z : ℂ => z⁻¹) '' diskRoots h = AntennaRetraction.closedExteriorRoots (h:ℤ) := by
  have hh0 : (0:ℤ) ≤ h := by positivity
  apply Subset.antisymm
  · rintro z ⟨w,hw,rfl⟩
    refine ⟨(rootClosure_inv_iff (h:ℤ) w).mpr hw.1,?_⟩
    change 1 ≤ ‖w⁻¹‖
    rw [norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr (diskRoots_nonzero hw))).mpr hw.2.2
  · intro z hz
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz.2
    have hroot : z⁻¹ ∈ rootClosure (h:ℤ) := (rootClosure_inv_iff (h:ℤ) z).mpr hz.1
    refine ⟨z⁻¹,⟨hroot,?_,?_⟩,inv_inv z⟩
    · simpa only [Int.cast_natCast] using
        RealSlice.rootClosure_norm_lower hh0 hroot (inv_ne_zero (norm_pos_iff.mp hzpos))
    · rw [norm_inv]
      exact (inv_le_one₀ hzpos).mpr hz.2

theorem exterior_connected_of_disk_connected {h : ℕ}
    (hc : IsConnected (diskRoots h)) :
    IsConnected (AntennaRetraction.closedExteriorRoots (h:ℤ)) := by
  rw [←inverse_diskRoots]
  exact hc.image _ (continuousOn_inv₀.mono (fun z hz => diskRoots_nonzero hz))

end ArithmeticTopology.ParameterDisk
#print axioms ArithmeticTopology.ParameterDisk.diskRoots_isCompact
#print axioms ArithmeticTopology.ParameterDisk.diskRoots_nonzero
#print axioms ArithmeticTopology.ParameterDisk.unit_circle_subset_diskRoots
#print axioms ArithmeticTopology.ParameterDisk.diskRoots_iff_address_zero
#print axioms ArithmeticTopology.ParameterDisk.inverse_diskRoots
#print axioms ArithmeticTopology.ParameterDisk.exterior_connected_of_disk_connected
