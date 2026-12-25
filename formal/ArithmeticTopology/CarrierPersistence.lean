import ArithmeticTopology.AttractorParameter

/-! Robust crossing data at a single actual attractor suffice for regularity.
All parameter-neighborhood, moving-address and small-gap premises are derived. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ArithmeticTopology.CarrierPersistence
open ActualAttractor AttractorParameter CylinderCarriers

/-- Single-parameter robust carriers imply the actual closure-of-interior
conclusion. The remaining premise is purely planar: crossing persists for
small changes of four fixed anchors and the translation. -/
theorem closure_interior_core_of_robust_base_carrier {h : ℕ} (hh : 1 ≤ h)
    {c : ℂ} (hc : 1 < ‖c‖) (hroot : c ∈ rootClosure (h : ℤ))
    {D : Set ℂ} (hD : IsOpen D) (hED : attractor h c⁻¹ ⊆ D)
    {a₀ a₁ b₀ b₁ w : ℂ}
    (ha₀ : a₀ ∈ attractor h c⁻¹) (ha₁ : a₁ ∈ attractor h c⁻¹)
    (hb₀ : b₀ ∈ attractor h c⁻¹) (hb₁ : b₁ ∈ attractor h c⁻¹)
    {η : ℝ} (hη : 0 < η)
    (hcross : ∀ A₀ A₁ B₀ B₁ v : ℂ,
      dist A₀ a₀ < η → dist A₁ a₁ < η → dist B₀ b₀ < η → dist B₁ b₁ < η →
      ‖v-w‖ < η → CrossingCarrier D A₀ A₁ B₀ B₁ v) :
    c ∈ closure (interior (coreClosure (h : ℤ))) := by
  have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans zero_lt_one hc))
  have hz : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  obtain ⟨aa₀,rfl⟩ := ha₀
  obtain ⟨aa₁,rfl⟩ := ha₁
  obtain ⟨ab₀,rfl⟩ := hb₀
  obtain ⟨ab₁,rfl⟩ := hb₁
  obtain ⟨ε,hε,hcarrier⟩ := carrier_thickening_persists hz hD hED
  obtain ⟨d,hd,hs⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hh hc).mp hroot
  obtain ⟨x,hx,y,hy,hxy⟩ := hasSum_digits_implies_adjacent_overlap hz d hd hs
  have hover : ∃ x ∈ attractor h c⁻¹, ∃ y ∈ attractor h c⁻¹,
      piece h c⁻¹ 0 x = piece h c⁻¹ ⟨1,by omega⟩ y := by
    refine ⟨x,hx,y,hy,?_⟩
    dsimp [piece,digit]
    push_cast
    linear_combination hxy
  have hnear := adjacent_overlap_nearby hh hz hover (show 0 < 2*ε by positivity)
  have haddr := eventually_uniform_address_variation (h := h) hz hη
  have hinv : Tendsto (fun y : ℂ => y⁻¹) (𝓝 c) (𝓝 c⁻¹) := continuousAt_inv₀ hc0
  have hext : ∀ᶠ y in 𝓝 c, 1 < ‖y‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hc
  have hall : ∀ᶠ y in 𝓝 c, 1 < ‖y‖ ∧ thickening ε (attractor h y⁻¹) ⊆ D ∧
      (∃ x ∈ attractor h y⁻¹, ∃ v ∈ attractor h y⁻¹,
        dist (piece h y⁻¹ 0 x) (piece h y⁻¹ ⟨1,by omega⟩ v) < 2*ε) ∧
      (∀ a : Address h, dist (addressValue h y⁻¹ a) (addressValue h c⁻¹ a) < η) := by
    filter_upwards [hext,hinv.eventually hcarrier,hinv.eventually hnear,hinv.eventually haddr]
      with y hy hcy hny hay
    exact ⟨hy,hcy,hny,hay⟩
  obtain ⟨U,hUsub,hU,hcU⟩ := _root_.mem_nhds_iff.mp hall
  apply closure_interior_core_of_crossing_carriers hh hc hroot hU hcU
    (fun y hy => (hUsub hy).1)
    (fun y => addressValue h y⁻¹ aa₀) (fun y => addressValue h y⁻¹ aa₁)
    (fun y => addressValue h y⁻¹ ab₀) (fun y => addressValue h y⁻¹ ab₁)
    w (ε := 2*ε) hη
  · intro y hy
    simpa only [mul_div_cancel_left₀ ε (by norm_num : (2:ℝ) ≠ 0)] using (hUsub hy).2.1
  · intro y _; exact ⟨aa₀,rfl⟩
  · intro y _; exact ⟨aa₁,rfl⟩
  · intro y _; exact ⟨ab₀,rfl⟩
  · intro y _; exact ⟨ab₁,rfl⟩
  · intro y hy; exact (hUsub hy).2.2.1
  · intro y hy v hv
    have ha := (hUsub hy).2.2.2
    exact hcross _ _ _ _ v (ha aa₀) (ha aa₁) (ha ab₀) (ha ab₁) hv

end ArithmeticTopology.CarrierPersistence
#print axioms ArithmeticTopology.CarrierPersistence.closure_interior_core_of_robust_base_carrier
