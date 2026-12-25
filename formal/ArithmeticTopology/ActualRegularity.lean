import ArithmeticTopology.RobustAccess
import ArithmeticTopology.AccessRays
import ArithmeticTopology.SupportFace
import ArithmeticTopology.WholePlaneGeometry
import ArithmeticTopology.Classification

/-! Regularity of the actual whole-plane nonreal-root closure.
The geometric carrier is constructed from the actual support gap; reciprocal
invariance and the annulus complete the argument throughout the plane. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ArithmeticTopology.ActualRegularity

/-- Above the area threshold, every nonreal point of the actual root closure
is approached by planar interior points of the actual core. -/
theorem outer_nonreal_regular {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (hc : 1 < ‖c‖) (him : c.im ≠ 0) (hroot : c ∈ rootClosure (h : ℤ))
    (hrad : (h : ℝ)+1 < ‖c‖^2) :
    c ∈ closure (interior (coreClosure (h : ℤ))) := by
  have hc0 : c ≠ 0 := by intro he; simp [he] at him
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have him' : (c⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr him) (Complex.normSq_pos.mpr hc0).ne'
  have hsmall : ((h : ℝ)+1)*‖c⁻¹‖^2 < 1 := by
    rw [norm_inv,inv_pow,← div_eq_mul_inv]
    exact (div_lt_one (sq_pos_of_pos (norm_pos_iff.mpr hc0))).mpr hrad
  obtain ⟨x,hx,hx2,hupper,t,ht0,ht2,hgap⟩ :=
    SupportFace.actual_upper_support_gap hh hz him' hsmall
  obtain ⟨D,b₁,w,η,hD,hED,hb₁,hη,haccess⟩ :=
    RobustAccess.exists_robust_access (ActualAttractor.attractor_isCompact hz)
      hx hx2 hupper ht0 ht2 hgap
  apply CarrierPersistence.closure_interior_core_of_robust_base_carrier hh hc hroot
    hD hED hx hx2 hx hb₁ hη
  intro A₀ A₁ B₀ B₁ v hA₀ hA₁ hB₀ hB₁ hv
  obtain ⟨h0,h1,h2,ha0,ha1,hb0,hb1⟩ := haccess A₀ A₁ B₀ B₁ v hA₀ hA₁ hB₀ hB₁ hv
  exact AccessRays.crossingCarrier_of_upward_access h0 h1 h2 ha0 ha1 hb0 hb1

/-- Inversion preserves the planar interior of the actual core. -/
theorem interior_core_inv_mem {h : ℕ} {z : ℂ}
    (hz : z ∈ interior (coreClosure (h : ℤ))) :
    z⁻¹ ∈ interior (coreClosure (h : ℤ)) := by
  have hz0 : z ≠ 0 := by
    intro he
    exact Classification.zero_not_mem_core (by positivity : (0 : ℤ) ≤ h) (he ▸ interior_subset hz)
  apply mem_interior_iff_mem_nhds.mpr
  have hn : ∀ᶠ y in 𝓝 z, y ∈ coreClosure (h : ℤ) :=
    (isOpen_interior.eventually_mem hz).mono (fun _ hy => interior_subset hy)
  have hinv : Tendsto (fun y : ℂ => y⁻¹) (𝓝 (z⁻¹)) (𝓝 z) := by
    simpa only [ContinuousAt, inv_inv] using (continuousAt_inv₀ (inv_ne_zero hz0))
  exact (hinv.eventually hn).mono (fun y hy => (coreClosure_inv_iff (h : ℤ) y).mp hy)

/-- Inversion preserves the closure of the core's planar interior. -/
theorem closure_interior_core_inv_mem {h : ℕ} {z : ℂ}
    (hz : z ∈ closure (interior (coreClosure (h : ℤ)))) :
    z⁻¹ ∈ closure (interior (coreClosure (h : ℤ))) := by
  have hsub : closure (interior (coreClosure (h : ℤ))) ⊆ coreClosure (h : ℤ) :=
    closure_minimal interior_subset isClosed_closure
  have hz0 : z ≠ 0 := by
    intro he
    exact Classification.zero_not_mem_core (by positivity : (0 : ℤ) ≤ h) (he ▸ hsub hz)
  have himage : (fun y : ℂ => y⁻¹) '' interior (coreClosure (h : ℤ)) ⊆
      interior (coreClosure (h : ℤ)) := by
    rintro _ ⟨y,hy,rfl⟩
    exact interior_core_inv_mem hy
  exact closure_mono himage (mem_closure_image (continuousAt_inv₀ hz0) hz)

/-- The closed outer half of the guaranteed annulus lies in the closure of
planar core interior, including the area-threshold circle. -/
theorem closed_annulus_regular {h : ℕ} (hh : 1 ≤ h) {z : ℂ}
    (hlo : 1 ≤ ‖z‖) (hhi : ‖z‖^2 ≤ (h : ℝ)+1) :
    z ∈ closure (interior (coreClosure (h : ℤ))) := by
  have hH : 1 < (h : ℝ)+1 := by exact_mod_cast (show 1 < h+1 by omega)
  have hH0 : 0 < (h : ℝ)+1 := by positivity
  have hsqrt : 0 < Real.sqrt ((h : ℝ)+1) := Real.sqrt_pos.mpr hH0
  have hball : z ∈ closure (ball (0 : ℂ) (Real.sqrt ((h : ℝ)+1))) := by
    rw [closure_ball (0 : ℂ) hsqrt.ne',mem_closedBall_zero_iff]
    exact Real.le_sqrt_of_sq_le hhi
  have hlow : ((h : ℝ)+1)⁻¹ < ‖z‖^2 := by
    have hi := inv_lt_one_of_one_lt₀ hH
    nlinarith [norm_nonneg z]
  have hopen : IsOpen {w : ℂ | ((h : ℝ)+1)⁻¹ < ‖w‖^2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hinter := hopen.closure_inter ⟨hball,hlow⟩
  apply closure_mono (s := ball (0 : ℂ) (Real.sqrt ((h : ℝ)+1)) ∩
    {w : ℂ | ((h : ℝ)+1)⁻¹ < ‖w‖^2}) ?_ hinter
  intro w hw
  apply WholePlaneGeometry.annulus_mem_interior_core hh hw.2
  have hn : ‖w‖ < Real.sqrt ((h : ℝ)+1) := by simpa using hw.1
  exact (Real.lt_sqrt (norm_nonneg w)).mp hn

/-- Every nonreal point of the actual exterior root closure is approached by
planar interior points of the core; no geometric input remains assumed. -/
theorem exterior_nonreal_regular {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (hc : 1 < ‖c‖) (him : c.im ≠ 0) (hroot : c ∈ rootClosure (h : ℤ)) :
    c ∈ closure (interior (coreClosure (h : ℤ))) := by
  by_cases hrad : ‖c‖^2 ≤ (h : ℝ)+1
  · exact closed_annulus_regular hh hc.le hrad
  · exact outer_nonreal_regular hh hc him hroot (lt_of_not_ge hrad)

/-- Whole-plane regularity at every nonreal point of the actual root closure,
including the unit circle and the reciprocal inner region. -/
theorem nonreal_regular {h : ℕ} (hh : 1 ≤ h) {c : ℂ}
    (him : c.im ≠ 0) (hroot : c ∈ rootClosure (h : ℤ)) :
    c ∈ closure (interior (coreClosure (h : ℤ))) := by
  rcases lt_trichotomy 1 ‖c‖ with hc | hc | hc
  · exact exterior_nonreal_regular hh hc him hroot
  · exact subset_closure (WholePlaneGeometry.unit_circle_mem_interior_core hh hc.symm)
  · have hc0 : c ≠ 0 := by intro he; simp [he] at him
    have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hi : 1 < ‖c⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ hn).mpr hc
    have him' : (c⁻¹).im ≠ 0 := by
      rw [Complex.inv_im]
      exact div_ne_zero (neg_ne_zero.mpr him) (Complex.normSq_pos.mpr hc0).ne'
    have hr := exterior_nonreal_regular hh hi him' ((rootClosure_inv_iff (h : ℤ) c).mpr hroot)
    simpa only [inv_inv] using closure_interior_core_inv_mem hr

/-- The actual nonreal-root closure is regular closed on the whole plane. -/
theorem core_eq_closure_interior_core {h : ℕ} (hh : 1 ≤ h) :
    coreClosure (h : ℤ) = closure (interior (coreClosure (h : ℤ))) := by
  apply Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    intro z hz
    exact nonreal_regular hh hz.2 (subset_closure hz.1)
  · exact closure_minimal interior_subset isClosed_closure

/-- The actual core is exactly the closure of the planar interior of the full
bounded-height root closure, with no exterior restriction. -/
theorem core_eq_closure_interior_rootClosure {h : ℕ} (hh : 1 ≤ h) :
    coreClosure (h : ℤ) = closure (interior (rootClosure (h : ℤ))) := by
  rw [GeometricInputs.interior_rootClosure_eq_interior_core]
  exact core_eq_closure_interior_core hh

end ArithmeticTopology.ActualRegularity
#print axioms ArithmeticTopology.ActualRegularity.outer_nonreal_regular
#print axioms ArithmeticTopology.ActualRegularity.core_eq_closure_interior_rootClosure
