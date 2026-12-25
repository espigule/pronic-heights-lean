import ArithmeticTopology.SupportFace

/-! Uniform parameter persistence for the actual digit-series attractor.
All address and neighborhood conclusions are derived from the convergent
series on the compact full address space. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace ArithmeticTopology.AttractorParameter
open ActualAttractor

private theorem digit_bound (h : ℕ) (i : Fin (h+1)) : |digit h i| ≤ (h : ℤ) := by
  have hi : (i.val : ℤ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℤ) ≤ i.val := by positivity
  apply abs_le.mpr
  dsimp [digit]
  constructor <;> omega

/-- Evaluation is jointly continuous in the contraction parameter and its
entire infinite address at every parameter in the open unit disk. -/
theorem addressValue_joint_continuousAt {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (a : Address h) :
    ContinuousAt (fun p : ℂ × Address h => addressValue h p.1 p.2) (z,a) := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
  let S : Set (ℂ × Address h) := {p | ‖p.1‖ < r}
  have hc : ContinuousOn (fun p : ℂ × Address h => addressValue h p.1 p.2) S := by
    unfold addressValue
    refine continuousOn_tsum (u := fun n : ℕ => (h : ℝ)*r^n) ?_
      ((summable_geometric_of_lt_one hr0 hr).mul_left (h : ℝ)) ?_
    · intro n
      have hd : Continuous (fun p : ℂ × Address h => (digit h (p.2 n) : ℂ)) :=
        (continuous_of_discreteTopology : Continuous (fun i : Fin (h+1) => (digit h i : ℂ))).comp
          ((continuous_apply n).comp continuous_snd)
      exact (hd.mul (continuous_fst.pow n)).continuousOn
    · intro n p hp
      have hpr : ‖p.1‖ ≤ r := hp.le
      have hd : |(digit h (p.2 n) : ℝ)| ≤ (h : ℝ) := by exact_mod_cast digit_bound h (p.2 n)
      rw [norm_mul, Complex.norm_intCast, norm_pow]
      exact mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) hpr _)
        (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg h)
  exact hc.continuousAt ((isOpen_lt (continuous_norm.comp continuous_fst)
    continuous_const).mem_nhds hzr)

/-- Every address moves by less than epsilon throughout one common parameter
neighborhood. Thus both directions of Hausdorff approximation are controlled. -/
theorem eventually_uniform_address_variation {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ a : Address h,
      dist (addressValue h w a) (addressValue h z a) < ε := by
  have h := (isCompact_univ : IsCompact (Set.univ : Set (Address h))).eventually_forall_of_forall_eventually
    (x₀ := z) (P := fun w a => dist (addressValue h w a) (addressValue h z a) < ε) ?_
  · simpa only [Set.mem_univ, forall_true_left] using h
  · intro a _
    have hc := (addressValue_joint_continuousAt hz a).dist
      ((addressValue_continuous hz).continuousAt.comp continuous_snd.continuousAt)
    have hc0 : Tendsto (fun p : ℂ × Address h =>
        dist (addressValue h p.1 p.2) (addressValue h z p.2)) (𝓝 (z,a)) (𝓝 0) := by
      simpa using hc
    exact hc0.eventually_lt_const hε

/-- A fixed open carrier containing the actual attractor continues to contain
a uniformly positive thickening of every sufficiently nearby attractor. -/
theorem carrier_thickening_persists {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    {D : Set ℂ} (hD : IsOpen D) (hED : attractor h z ⊆ D) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w in 𝓝 z,
      thickening ε (attractor h w) ⊆ D := by
  obtain ⟨δ,hδ,hsub⟩ := (attractor_isCompact hz).exists_thickening_subset_open hD hED
  refine ⟨δ/2,half_pos hδ,?_⟩
  filter_upwards [eventually_uniform_address_variation hz (half_pos hδ)] with w hw
  intro p hp
  obtain ⟨x,⟨a,rfl⟩,hpx⟩ := mem_thickening_iff.mp hp
  apply hsub
  apply mem_thickening_iff.mpr
  refine ⟨addressValue h z a,⟨a,rfl⟩,?_⟩
  exact (dist_triangle p (addressValue h w a) (addressValue h z a)).trans_lt
    (by linarith [hw a])

/-- A genuine adjacent-piece intersection supplies arbitrarily close actual
piece witnesses for every nearby parameter. -/
theorem adjacent_overlap_nearby {h : ℕ} (hh : 1 ≤ h) {z : ℂ} (hz : ‖z‖ < 1)
    (hover : ∃ x ∈ attractor h z, ∃ y ∈ attractor h z,
      piece h z 0 x = piece h z ⟨1,by omega⟩ y)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∃ x ∈ attractor h w, ∃ y ∈ attractor h w,
      dist (piece h w 0 x) (piece h w ⟨1,by omega⟩ y) < ε := by
  obtain ⟨x,⟨a,rfl⟩,y,⟨b,rfl⟩,he⟩ := hover
  have ha : ContinuousAt (fun w => addressValue h w a) z :=
    (addressValue_joint_continuousAt hz a).comp (f := fun w : ℂ => (w,a))
      (show ContinuousAt (fun w : ℂ => (w,a)) z from continuousAt_id.prodMk continuousAt_const)
  have hb : ContinuousAt (fun w => addressValue h w b) z :=
    (addressValue_joint_continuousAt hz b).comp (f := fun w : ℂ => (w,b))
      (show ContinuousAt (fun w : ℂ => (w,b)) z from continuousAt_id.prodMk continuousAt_const)
  have hd : ContinuousAt (fun w => dist (piece h w 0 (addressValue h w a))
      (piece h w ⟨1,by omega⟩ (addressValue h w b))) z :=
    (continuousAt_const.add (continuousAt_id.mul ha)).dist
      (continuousAt_const.add (continuousAt_id.mul hb))
  have hv : dist (piece h z 0 (addressValue h z a))
      (piece h z ⟨1,by omega⟩ (addressValue h z b)) < ε := by simpa [he] using hε
  filter_upwards [hd.eventually_lt_const hv] with w hw
  exact ⟨addressValue h w a,⟨a,rfl⟩,addressValue h w b,⟨b,rfl⟩,hw⟩

end ArithmeticTopology.AttractorParameter
#print axioms ArithmeticTopology.AttractorParameter.addressValue_joint_continuousAt
#print axioms ArithmeticTopology.AttractorParameter.eventually_uniform_address_variation
#print axioms ArithmeticTopology.AttractorParameter.carrier_thickening_persists
#print axioms ArithmeticTopology.AttractorParameter.adjacent_overlap_nearby
