import ArithmeticTopology.SquareEndpointWitnesses

/-! The extremal integer tip at square height is inactive in the actual core. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace ArithmeticTopology.SquareEndpointInactive
open MonicRootSeries RealAccumulation SecondSecant SquareEndpointWitnesses

theorem endpoint_not_mem_core {q:ℕ} (hq:3≤q) : ((q:ℂ)+1)∉coreClosure ((q:ℤ)^2) := by
  intro hcore
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  have hc0:((q:ℂ)+1)≠0 := by exact_mod_cast (show (q:ℝ)+1≠0 by linarith)
  have hnorm:‖((q:ℂ)+1)‖=(q:ℝ)+1 := by
    have he:((q:ℂ)+1)=(((q:ℝ)+1:ℝ):ℂ) := by push_cast; rfl
    rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  have hopen : IsOpen {w:ℂ | 1<‖w‖} := isOpen_lt continuous_const continuous_norm
  have hlocal : ((q:ℂ)+1)∈closure (nonrealRootSet ((q:ℤ)^2)∩{w:ℂ | 1<‖w‖}) :=
    hopen.closure_inter ⟨hcore,by change 1<‖((q:ℂ)+1)‖; rw [hnorm]; linarith⟩
  have himage := mem_closure_image (continuousAt_inv₀ hc0) hlocal
  have hcen:((q:ℂ)+1)⁻¹=(SquareEndpointWitnesses.center q:ℂ) := by simp [SquareEndpointWitnesses.center]
  have hcball:((q:ℂ)+1)⁻¹∈ball (0:ℂ) (1/2:ℝ) := by
    rw [hcen,mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (center_bounds hq).1]
    linarith [(center_bounds hq).2]
  have hin : (SquareEndpointWitnesses.center q:ℂ)∈closure
      ((Inv.inv '' (nonrealRootSet ((q:ℤ)^2)∩{w:ℂ | 1<‖w‖}))∩ball (0:ℂ) (1/2:ℝ)) := by
    simpa only [hcen] using isOpen_ball.closure_inter ⟨himage,hcball⟩
  have hsub : (Inv.inv '' (nonrealRootSet ((q:ℤ)^2)∩{w:ℂ | 1<‖w‖}))∩ball (0:ℂ) (1/2:ℝ)⊆witnesses q := by
    rintro _ ⟨⟨w,⟨hw,hwext⟩,rfl⟩,hwball⟩
    have hheight:1≤q^2 := by nlinarith
    obtain ⟨d,hd,hsum⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hheight hwext).mp
      (by simpa only [Nat.cast_pow] using subset_closure hw.1)
    have hv : RootSeries.integerDigitFunction d w⁻¹=0 := by
      simp only [RootSeries.integerDigitFunction,hsum.tsum_eq,sub_self]
    have hn : ‖w⁻¹‖<1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hwext
    have hi : (w⁻¹).im≠0 := reciprocal_nonreal hw.2
    have hne:w⁻¹≠(SquareEndpointWitnesses.center q:ℂ) := by
      intro he; apply hi; rw [he]; rfl
    exact mem_witnesses_of_distinct hq (by simpa only [Nat.cast_pow] using hd)
      (le_of_lt (by simpa only [mem_ball,dist_zero_right] using hwball)) hne hv
      (secantSeries_zero_of_nonreal_zero hd hn hi hv)
  exact center_not_mem hq ((witnesses_closed hq).closure_subset_iff.mpr hsub hin)

end ArithmeticTopology.SquareEndpointInactive
#print axioms ArithmeticTopology.SquareEndpointInactive.endpoint_not_mem_core
