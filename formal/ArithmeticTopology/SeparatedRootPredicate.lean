import ArithmeticTopology.CoefficientAddresses
import ArithmeticTopology.AttractorParameter

/-! An isolated compact part of the parameter-zero set determines a clopen
predicate on the actual compact space of integer coefficient addresses. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.SeparatedRootPredicate
open CoefficientAddresses

def hasRootIn (h : ℕ) (K : Set ℂ) : Set (Address h) :=
  {a | ∃ z ∈ K, F h a z = 0}

/-- The actual restricted series is jointly continuous in its infinite
coefficient address and its parameter inside the open unit disk. -/
theorem F_joint_continuousAt {h : ℕ} (a : Address h) {z : ℂ} (hz : ‖z‖ < 1) :
    ContinuousAt (fun p : Address h × ℂ => F h p.1 p.2) (a,z) := by
  obtain ⟨r,hzr,hr⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hzr.le
  let S : Set (Address h × ℂ) := {p | ‖p.2‖ < r}
  have hc : ContinuousOn (fun p : Address h × ℂ => F h p.1 p.2) S := by
    unfold F RootSeries.integerDigitFunction
    apply continuousOn_const.sub
    refine continuousOn_tsum (u := fun n : ℕ => (h : ℝ)*r^(n+1)) ?_ ?_ ?_
    · intro n
      have hd : Continuous (fun p : Address h × ℂ => (digits h p.1 n : ℂ)) :=
        (continuous_of_discreteTopology : Continuous (fun i : Fin (2*h+1) => (coeff h i : ℂ))).comp
          ((continuous_apply n).comp continuous_fst)
      exact (hd.mul (continuous_snd.pow (n+1))).continuousOn
    · simpa only [pow_succ] using
        ((summable_geometric_of_lt_one hr0 hr).mul_right r).mul_left (h : ℝ)
    · intro n p hp
      have hd : |(digits h p.1 n : ℝ)| ≤ (h : ℝ) := by exact_mod_cast digits_bound h p.1 n
      rw [norm_mul,Complex.norm_intCast,norm_pow]
      exact mul_le_mul hd (pow_le_pow_left₀ (norm_nonneg _) hp.le _)
        (pow_nonneg (norm_nonneg _) _) (Nat.cast_nonneg h)
  exact hc.continuousAt ((isOpen_lt (continuous_norm.comp continuous_snd)
    continuous_const).mem_nhds hzr)

/-- On a compact parameter set inside the disk, all values of an address
series vary uniformly as its address varies. -/
theorem eventually_uniform_variation {h : ℕ} (a : Address h) {K : Set ℂ}
    (hK : IsCompact K) (hunit : ∀ z ∈ K, ‖z‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝 a, ∀ z ∈ K, ‖F h b z-F h a z‖ < ε := by
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  have hc := (F_joint_continuousAt a (hunit z hz)).sub
    ((F_joint_continuousAt a (hunit z hz)).comp
      (f := fun p : Address h × ℂ => (a,p.2))
      (continuousAt_const.prodMk continuous_snd.continuousAt))
  have hn : Tendsto (fun p : Address h × ℂ => ‖F h p.1 p.2-F h a p.2‖)
      (𝓝 (a,z)) (𝓝 0) := by simpa [ContinuousAt] using hc.norm
  exact hn.eventually_lt_const hε

/-- Compactness keeps limits of roots inside the selected compact set. -/
theorem hasRootIn_isClosed {h : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (hunit : ∀ z ∈ K, ‖z‖ < 1) : IsClosed (hasRootIn h K) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : Address h × K → ℂ := fun p => F h p.1 p.2
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (F_joint_continuousAt p.1 (hunit p.2 p.2.property)).comp
      (f := fun p : Address h × K => (p.1,(p.2 : ℂ)))
      (continuous_fst.continuousAt.prodMk
        ((continuous_subtype_val.comp continuous_snd).continuousAt))
  have he : hasRootIn h K = Prod.fst '' (g ⁻¹' {0}) := by
    ext a
    constructor
    · rintro ⟨z,hz,hf⟩
      exact ⟨(a,⟨z,hz⟩),hf,rfl⟩
    · rintro ⟨⟨b,z⟩,hf,rfl⟩
      exact ⟨z,z.property,hf⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_singleton.preimage hg)

/-- If no root touches the selected compact set's boundary, analytic zero
stability makes root existence open in the address. -/
theorem hasRootIn_isOpen {h : ℕ} {K : Set ℂ}
    (hunit : ∀ z ∈ K, ‖z‖ < 1)
    (hinside : ∀ a : Address h, ∀ z ∈ K, F h a z=0 → z ∈ interior K) :
    IsOpen (hasRootIn h K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  obtain ⟨z,hz,hfz⟩ := ha
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp (hinside a z hz hfz))
  obtain ⟨r,hr,hrε,hunitr,hboundary⟩ :=
    RootSeries.exists_isolating_ball (digits h a) (digits_bound h a) (hunit z hz) hε
  have hf := RootSeries.integerDigitFunction_differentiableOn (digits h a) (digits_bound h a)
  obtain ⟨δ,hδ,hstable⟩ := RootSeries.uniform_zero_stability hr
    (hf.continuousOn.mono hunitr) hfz hboundary
  filter_upwards [eventually_uniform_variation a (isCompact_closedBall z r)
    (fun w hw => by simpa using hunitr hw) hδ] with b hb
  have hdiff := RootSeries.integerDigitFunction_differentiableOn (digits h b) (digits_bound h b)
  have hg : DiffContOnCl ℂ (F h b) (ball z r) := by
    refine ⟨hdiff.mono (ball_subset_closedBall.trans hunitr),?_⟩
    rw [closure_ball z hr.ne']
    exact hdiff.continuousOn.mono hunitr
  obtain ⟨w,hw,hfw⟩ := hstable (F h b) hg hb
  exact ⟨w,hball (ball_subset_ball hrε.le hw),hfw⟩

theorem hasRootIn_isClopen {h : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (hunit : ∀ z ∈ K, ‖z‖ < 1)
    (hinside : ∀ a : Address h, ∀ z ∈ K, F h a z=0 → z ∈ interior K) :
    IsClopen (hasRootIn h K) :=
  ⟨hasRootIn_isClosed hK hunit,hasRootIn_isOpen hunit hinside⟩

end ArithmeticTopology.SeparatedRootPredicate
#print axioms ArithmeticTopology.SeparatedRootPredicate.F_joint_continuousAt
#print axioms ArithmeticTopology.SeparatedRootPredicate.eventually_uniform_variation
#print axioms ArithmeticTopology.SeparatedRootPredicate.hasRootIn_isClosed
#print axioms ArithmeticTopology.SeparatedRootPredicate.hasRootIn_isOpen
#print axioms ArithmeticTopology.SeparatedRootPredicate.hasRootIn_isClopen
