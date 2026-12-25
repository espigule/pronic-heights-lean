import ArithmeticTopology.Continuation
import ArithmeticTopology.RootSeries
import ArithmeticTopology.GeometricInputs
import ArithmeticTopology.StripInvariance
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Compactness.Compact

/-!
# Parameter persistence for the actual two-coordinate digit map

The map below is the manuscript's complex perturbation of the real `(P,V)`
map. Compact strict return covers and finite strict entries are propagated
in the parameter, and their bounded complex orbits yield actual restricted
power-series zeros. No parameter-persistence conclusion is a premise.
-/

noncomputable section
open Set Filter Finset
open scoped Topology

namespace ArithmeticTopology.ParameterPersistence

/-- The continuously extended real-coordinate digit map at complex parameters. -/
def jetStep (c : ℂ) (d : ℤ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let p := c.re * s.1 - (d:ℝ) + (c.im^2/c.re) * (s.1-s.2)
  (p, c.re * s.2 + p)

/-- Reconstruct the scalar complex remainder from the two real coordinates. -/
def decode (c : ℂ) (s : ℝ × ℝ) : ℂ :=
  (s.1:ℂ) + Complex.I * ((c.im/c.re * (s.2-s.1) : ℝ):ℂ)

/-- At a real parameter the extended map is exactly the real jet recurrence. -/
theorem jetStep_real (x : ℝ) (d : ℤ) (s : ℝ × ℝ) :
    jetStep (x:ℂ) d s = InvariantOrbits.realStep x (d:ℝ) s := by
  simp only [jetStep, Complex.ofReal_re, Complex.ofReal_im, zero_pow (by decide : (2:ℕ) ≠ 0),
    zero_div, zero_mul, add_zero, InvariantOrbits.realStep]
  congr 1
  ring

/-- The initial state reconstructs the normalized scalar remainder one. -/
theorem decode_unit (c : ℂ) : decode c (1,1) = 1 := by
  simp [decode]

/-- Reconstruction intertwines the actual complex scalar digit recurrence. -/
theorem decode_step (c : ℂ) (hc : c.re ≠ 0) (d : ℤ) (s : ℝ × ℝ) :
    decode c (jetStep c d s) = c * decode c s - (d:ℂ) := by
  apply Complex.ext <;>
    simp only [decode, jetStep, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.intCast_re,
      Complex.intCast_im] <;> field_simp <;> ring_nf

/-- The extended digit map is jointly continuous away from `Re c = 0`. -/
theorem jetStep_continuousAt (c : ℂ) (hc : c.re ≠ 0) (d : ℤ) (s : ℝ × ℝ) :
    ContinuousAt (fun q : ℂ × (ℝ × ℝ) => jetStep q.1 d q.2) (c,s) := by
  have ha : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => q.1.re) (c,s) :=
    Complex.continuous_re.continuousAt.comp continuousAt_fst
  have hb : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => q.1.im) (c,s) :=
    Complex.continuous_im.continuousAt.comp continuousAt_fst
  have hp : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => q.2.1) (c,s) :=
    continuousAt_fst.comp continuousAt_snd
  have hv : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => q.2.2) (c,s) :=
    continuousAt_snd.comp continuousAt_snd
  have hfirst := (ha.mul hp).sub (continuousAt_const (y := (d:ℝ))) |>.add
    (((hb.pow 2).div ha hc).mul (hp.sub hv))
  exact hfirst.prodMk ((ha.mul hv).add hfirst)

/-- The decoding map is continuous in the state at every fixed parameter. -/
theorem decode_continuous (c : ℂ) : Continuous (decode c) := by
  unfold decode
  fun_prop

/-- A fixed finite word depends continuously on parameter and initial state. -/
theorem word_continuousAt (c : ℂ) (hc : c.re ≠ 0) (ds : List ℤ) (s : ℝ × ℝ) :
    ContinuousAt (fun q : ℂ × (ℝ × ℝ) =>
      InvariantOrbits.run (jetStep q.1) ds q.2) (c,s) := by
  induction ds generalizing s with
  | nil => exact continuousAt_snd
  | cons d ds ih =>
    have hpair : ContinuousAt (fun q : ℂ × (ℝ × ℝ) =>
        (q.1, jetStep q.1 d q.2)) (c,s) :=
      continuousAt_fst.prodMk (jetStep_continuousAt c hc d s)
    exact ContinuousAt.comp (f := fun q : ℂ × (ℝ × ℝ) =>
      (q.1, jetStep q.1 d q.2)) (x := (c,s)) (ih (jetStep c d s)) hpair

/-- Compactness makes pointwise strict control persist uniformly in the state.
The digit selected at each state may vary and no continuous selection is needed. -/
theorem compact_strict_return_persists {P S D : Type*}
    [TopologicalSpace P] [TopologicalSpace S]
    (F : P → D → S → S) (K : Set S) (hK : IsCompact K) (p : P)
    (hcont : ∀ d s, s ∈ K →
      ContinuousAt (fun q : P × S => F q.1 d q.2) (p,s))
    (hreturn : ∀ s ∈ K, ∃ d, F p d s ∈ interior K) :
    ∀ᶠ q in 𝓝 p, ∀ s ∈ K, ∃ d, F q d s ∈ K := by
  apply hK.eventually_forall_of_forall_eventually
  intro s hs
  obtain ⟨d, hd⟩ := hreturn s hs
  have hev : ∀ᶠ q : P × S in 𝓝 (p,s), F q.1 d q.2 ∈ interior K :=
    (hcont d s hs).eventually (isOpen_interior.eventually_mem hd)
  exact hev.mono (fun q hq => ⟨d, interior_subset hq⟩)

/-- The finite scalar remainder identity holds at every nonzero complex parameter. -/
theorem complex_finite_tail {c : ℂ} (hc : c ≠ 0) {d Z : ℕ → ℂ}
    (hrec : ∀ n, Z (n+1) = c * Z n - d n) (n : ℕ) :
    ∑ k ∈ range n, d k * (c⁻¹)^(k+1) = Z 0 - Z n * (c⁻¹)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, hrec n, pow_succ]
    have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    calc
      Z 0 - Z n * c⁻¹ ^ n + d n * (c⁻¹ ^ n * c⁻¹) =
          Z 0 - (c*c⁻¹) * Z n * c⁻¹ ^ n + d n * (c⁻¹ ^ n * c⁻¹) := by rw [hci]; ring
      _ = Z 0 - (c*Z n-d n) * (c⁻¹^n*c⁻¹) := by ring

/-- A bounded complex scalar orbit determines an actual convergent digit series. -/
theorem bounded_complex_orbit_hasSum {c : ℂ} (hc : 1 < ‖c‖)
    {d Z : ℕ → ℂ} {B H : ℝ}
    (hrec : ∀ n, Z (n+1) = c * Z n - d n)
    (hZ : ∀ n, ‖Z n‖ ≤ B) (hd : ∀ n, ‖d n‖ ≤ H) :
    HasSum (fun n : ℕ => d n * (c⁻¹)^(n+1)) (Z 0) := by
  have hc0 : c ≠ 0 := by intro h; norm_num [h] at hc
  have hr0 : 0 ≤ ‖c⁻¹‖ := norm_nonneg _
  have hr1 : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have hs : Summable (fun n : ℕ => ‖c⁻¹‖^n) :=
    summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
  have hss : Summable (fun n : ℕ => ‖c⁻¹‖^(n+1)) := by
    simpa only [pow_succ] using hs.mul_right ‖c⁻¹‖
  have habs : Summable (fun n : ℕ => ‖d n * (c⁻¹)^(n+1)‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _)
      (fun n => ?_) (hss.mul_left H)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hd n) (pow_nonneg hr0 _)
  have htail : Tendsto (fun n : ℕ => Z n * (c⁻¹)^n) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (by simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul B)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hZ n) (pow_nonneg hr0 n)
  apply (hasSum_iff_tendsto_nat_of_summable_norm habs).mpr
  simp_rw [complex_finite_tail hc0 hrec]
  simpa using tendsto_const_nhds.sub htail

/-- A compact invariant region and a finite entry yield an infinite orbit
contained in one compact set, including every state of the initial word. -/
theorem orbit_from_compact_entry {S D : Type*} [TopologicalSpace S]
    (F : D → S → S) (K : Set S) (hK : IsCompact K)
    (hnext : ∀ s ∈ K, ∃ d, F d s ∈ K)
    (s₀ : S) (ds : List D) (hentry : InvariantOrbits.run F ds s₀ ∈ K) :
    ∃ (T : Set S), IsCompact T ∧ ∃ (states : ℕ → S) (digits : ℕ → D),
      states 0 = s₀ ∧ (∀ n, states n ∈ T) ∧
      ∀ n, states (n+1) = F (digits n) (states n) := by
  let T : Set S := K ∪ {s | s ∈ InvariantOrbits.intermediateStates F ds s₀}
  have hT : IsCompact T := hK.union (List.finite_toSet _).isCompact
  have hKT : ∀ s, s ∈ K → s ∈ T := fun s hs => Or.inl hs
  have hreturn : ∀ s, s ∈ K → ∃ d rest,
      InvariantOrbits.BoundedReturn F (fun s => s ∈ T) (fun s => s ∈ K) (d::rest) s := by
    intro s hs
    obtain ⟨d, hd⟩ := hnext s hs
    exact ⟨d, [], hKT s hs, hd⟩
  have hprefix : InvariantOrbits.BoundedReturn F (fun s => s ∈ T)
      (fun s => s ∈ K) ds s₀ := by
    apply (InvariantOrbits.boundedReturn_iff F _ _ ds s₀).mpr
    exact ⟨fun t ht => Or.inr ht, hentry⟩
  obtain ⟨states, digits, hzero, hstates, hrec⟩ :=
    InvariantOrbits.exists_orbit_of_bounded_entry_and_returns F
      (fun s => s ∈ T) (fun s => s ∈ K) hKT hreturn s₀ ⟨ds, hprefix⟩
  exact ⟨T, hT, states, digits, hzero, hstates, hrec⟩

/-- Relabelling a finite word commutes with its digit dynamics. -/
theorem run_map {S D E : Type*} (F : E → S → S) (f : D → E)
    (ds : List D) (s : S) :
    InvariantOrbits.run (fun d => F (f d)) ds s =
      InvariantOrbits.run F (ds.map f) s := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (F (f d) s)

/-- The actual integer digit system yields a restricted series as soon as
a finite word enters a compact invariant region. -/
theorem compact_jet_entry_hasSum {c : ℂ} (hc : 1 < ‖c‖) (hre : c.re ≠ 0)
    (h : ℤ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hnext : ∀ s ∈ K, ∃ d : {d : ℤ // |d| ≤ h}, jetStep c d.val s ∈ K)
    (ds : List {d : ℤ // |d| ≤ h})
    (hentry : InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ h} =>
      jetStep c d.val) ds (1,1) ∈ K) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n : ℕ => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  obtain ⟨T, hT, states, digits, hzero, hstates, hstep⟩ :=
    orbit_from_compact_entry (fun d : {d : ℤ // |d| ≤ h} => jetStep c d.val)
      K hK hnext (1,1) ds hentry
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn (decode_continuous c).continuousOn
  have hrec (n : ℕ) : decode c (states (n+1)) =
      c * decode c (states n) - ((digits n).val : ℂ) := by
    rw [hstep n]
    exact decode_step c hre (digits n).val (states n)
  have hd (n : ℕ) : ‖((digits n).val : ℂ)‖ ≤ (h:ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (digits n).property
  have hs := bounded_complex_orbit_hasSum hc hrec
    (fun n => hB (states n) (hstates n)) hd
  refine ⟨fun n => (digits n).val, fun n => (digits n).property, ?_⟩
  simpa only [hzero, decode_unit] using hs

/-- Fixed-word entry is continuous for the bounded integer digit alphabet. -/
theorem bounded_word_continuousAt (c : ℂ) (hc : c.re ≠ 0) (h : ℤ)
    (ds : List {d : ℤ // |d| ≤ h}) (s : ℝ × ℝ) :
    ContinuousAt (fun q : ℂ => InvariantOrbits.run
      (fun d : {d : ℤ // |d| ≤ h} => jetStep q d.val) ds s) c := by
  simp_rw [run_map]
  exact ContinuousAt.comp (f := fun q : ℂ => (q,s)) (x := c)
    (word_continuousAt c hc (ds.map Subtype.val) s)
    (continuousAt_id.prodMk continuousAt_const)

/-- Strict compact entry and returns for the actual digit map persist in a
complex parameter neighbourhood and produce actual restricted-series zeros. -/
theorem strict_jet_control_persists {c₀ : ℂ} (hc : 1 < ‖c₀‖) (hre : c₀.re ≠ 0)
    (h : ℤ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hreturn : ∀ s ∈ K, ∃ d : {d : ℤ // |d| ≤ h},
      jetStep c₀ d.val s ∈ interior K)
    (ds : List {d : ℤ // |d| ≤ h})
    (hentry : InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ h} =>
      jetStep c₀ d.val) ds (1,1) ∈ interior K) :
    ∀ᶠ c in 𝓝 c₀, ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n : ℕ => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  have hret := compact_strict_return_persists
    (fun c (d : {d : ℤ // |d| ≤ h}) s => jetStep c d.val s) K hK c₀
    (fun d s _hs => jetStep_continuousAt c₀ hre d.val s) hreturn
  have hent : ∀ᶠ c in 𝓝 c₀, InvariantOrbits.run
      (fun d : {d : ℤ // |d| ≤ h} => jetStep c d.val) ds (1,1) ∈ K :=
    ((bounded_word_continuousAt c₀ hre h ds (1,1)).eventually
      (isOpen_interior.eventually_mem hentry)).mono (fun _ hc => interior_subset hc)
  have hnorm : ∀ᶠ c : ℂ in 𝓝 c₀, 1 < ‖c‖ :=
    continuous_norm.continuousAt.eventually (eventually_gt_nhds hc)
  have hreal : ∀ᶠ c : ℂ in 𝓝 c₀, c.re ≠ 0 :=
    Complex.continuous_re.continuousAt.eventually_ne hre
  filter_upwards [hret, hent, hnorm, hreal] with c hrc hec hnc hrec
  exact compact_jet_entry_hasSum hnc hrec h K hK hrc ds hec

/-- The manuscript's real buffered-control mechanism, with its actual
integer digits, extends to a full complex neighbourhood of the real parameter. -/
theorem strict_real_jet_control_persists {x : ℝ} (hx : 1 < x)
    (h : ℤ) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hreturn : ∀ s ∈ K, ∃ d : {d : ℤ // |d| ≤ h},
      InvariantOrbits.realStep x (d.val:ℝ) s ∈ interior K)
    (ds : List {d : ℤ // |d| ≤ h})
    (hentry : InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ h} =>
      InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1) ∈ interior K) :
    ∀ᶠ c : ℂ in 𝓝 (x:ℂ), ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n : ℕ => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hnorm : 1 < ‖(x:ℂ)‖ := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx
  exact strict_jet_control_persists hnorm (by simpa using hx0.ne') h K hK
    (by simpa only [jetStep_real] using hreturn) ds
    (by
      have heq : (fun d : {d : ℤ // |d| ≤ h} => jetStep (x:ℂ) d.val) =
          (fun d : {d : ℤ // |d| ≤ h} => InvariantOrbits.realStep x (d.val:ℝ)) := by
        funext d s
        exact jetStep_real x d.val s
      rw [heq]
      exact hentry)

/-- Buffered real control gives actual interior of the bounded-height root
closure, using the proved root-series correspondence rather than assuming it. -/
theorem strict_real_jet_control_interior {x : ℝ} (hx : 1 < x)
    (h : ℤ) (hh : 1 ≤ h) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    (hreturn : ∀ s ∈ K, ∃ d : {d : ℤ // |d| ≤ h},
      InvariantOrbits.realStep x (d.val:ℝ) s ∈ interior K)
    (ds : List {d : ℤ // |d| ≤ h})
    (hentry : InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ h} =>
      InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1) ∈ interior K) :
    (x:ℂ) ∈ interior (rootClosure h) := by
  apply mem_interior_iff_mem_nhds.mpr
  have hs := strict_real_jet_control_persists hx h K hK hreturn ds hentry
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hxn : 1 < ‖(x:ℂ)‖ := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0] using hx
  have hn : ∀ᶠ c : ℂ in 𝓝 (x:ℂ), 1 < ‖c‖ :=
    continuous_norm.continuousAt.eventually (eventually_gt_nhds hxn)
  filter_upwards [hs, hn] with c hsc hnc
  obtain ⟨d, hd, hdSum⟩ := hsc
  exact RootSeries.exterior_series_zero_mem_rootClosure hh d hd hnc
    (by rw [hdSum.tsum_eq, sub_self])

/-- The original `(V,S)` coordinates reconstruct the unnormalized scalar
remainder used in the nearest-digit interior criterion. -/
def stripDecode (c : ℂ) (s : ℝ × ℝ) : ℂ :=
  ((2 * (‖c‖ * s.2 - c.re * s.1) : ℝ):ℂ) +
    Complex.I * ((2 * c.im * s.1 : ℝ):ℂ)

/-- The empty-word strip coordinates reconstruct the marked point `2c`. -/
theorem stripDecode_initial (c : ℂ) (hc : c ≠ 0) :
    stripDecode c (1, 2*c.re/‖c‖) = 2*c := by
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  apply Complex.ext <;>
    simp only [stripDecode, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.natCast_re, Complex.natCast_im] <;> field_simp; ring

/-- The exact complex scalar dynamics underlying the proved nearest-digit strip. -/
theorem stripDecode_step (c : ℂ) (hc : c ≠ 0) (d : ℤ) (s : ℝ × ℝ) :
    stripDecode c (StripInvariance.step ‖c‖ c.re d s) =
      c * stripDecode c s - 2*c*(d:ℂ) := by
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  have hsq : ‖c‖^2 = c.re^2 + c.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  apply Complex.ext
  · simp only [stripDecode, StripInvariance.step, Complex.add_re, Complex.mul_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_re, Complex.intCast_re,
      Complex.intCast_im, Complex.natCast_re, Complex.natCast_im]
    field_simp
    nlinarith [congrArg (fun t : ℝ => 2 * s.1 * t) hsq]
  · simp only [stripDecode, StripInvariance.step, Complex.add_re, Complex.mul_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.intCast_re,
      Complex.intCast_im, Complex.natCast_re, Complex.natCast_im]
    field_simp
    ring

/-- A positive square buffer around a point places it in the planar interior. -/
theorem square_buffer_interior {K : Set (ℝ × ℝ)} {s : ℝ × ℝ}
    {η : ℝ} (hη : 0 < η)
    (hbuffer : ∀ t : ℝ × ℝ, |t.1-s.1| ≤ η → |t.2-s.2| ≤ η → t ∈ K) :
    s ∈ interior K := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (Metric.ball_mem_nhds s hη)
  intro t ht
  have hdist : ‖t-s‖ < η := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
  have hf : |t.1-s.1| ≤ ‖t-s‖ := by simpa using norm_fst_le (t-s)
  have hs : |t.2-s.2| ≤ ‖t-s‖ := by simpa using norm_snd_le (t-s)
  exact hbuffer t (hf.trans hdist.le) (hs.trans hdist.le)

/-- The buffered-control conclusion for the actual integer polynomial root
core. This is the precise local implication used on compact order-seven bands. -/
theorem buffered_real_control_interior_core {x : ℝ} (hx : 1 < x)
    (h : ℤ) (hh : 1 ≤ h) (K : Set (ℝ × ℝ)) (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η)
    (hreturn : ∀ s ∈ K, ∃ d : {d : ℤ // |d| ≤ h}, ∀ t : ℝ × ℝ,
      |t.1-(InvariantOrbits.realStep x (d.val:ℝ) s).1| ≤ η →
      |t.2-(InvariantOrbits.realStep x (d.val:ℝ) s).2| ≤ η → t ∈ K)
    (ds : List {d : ℤ // |d| ≤ h})
    (hentry : ∀ t : ℝ × ℝ,
      |t.1-(InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ h} =>
        InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).1| ≤ η →
      |t.2-(InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ h} =>
        InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).2| ≤ η → t ∈ K) :
    (x:ℂ) ∈ interior (coreClosure h) := by
  rw [← GeometricInputs.interior_rootClosure_eq_interior_core]
  refine strict_real_jet_control_interior hx h hh K hK ?_ ds ?_
  · intro s hs
    obtain ⟨d, hd⟩ := hreturn s hs
    exact ⟨d, square_buffer_interior hη hd⟩
  · exact square_buffer_interior hη hentry

/-- An invariant region need only be contained in a compact set; this allows
the open nearest-digit strip, together with every finite entry-prefix state. -/
theorem orbit_from_bounded_region_entry {S D : Type*} [TopologicalSpace S]
    (F : D → S → S) (Q K : Set S) (hK : IsCompact K) (hQK : Q ⊆ K)
    (hnext : ∀ s ∈ Q, ∃ d, F d s ∈ Q)
    (s₀ : S) (ds : List D) (hentry : InvariantOrbits.run F ds s₀ ∈ Q) :
    ∃ (T : Set S), IsCompact T ∧ ∃ (states : ℕ → S) (digits : ℕ → D),
      states 0 = s₀ ∧ (∀ n, states n ∈ T) ∧
      ∀ n, states (n+1) = F (digits n) (states n) := by
  let T : Set S := K ∪ {s | s ∈ InvariantOrbits.intermediateStates F ds s₀}
  have hT : IsCompact T := hK.union (List.finite_toSet _).isCompact
  have hQT : ∀ s, s ∈ Q → s ∈ T := fun s hs => Or.inl (hQK hs)
  have hreturn : ∀ s, s ∈ Q → ∃ d rest,
      InvariantOrbits.BoundedReturn F (fun s => s ∈ T) (fun s => s ∈ Q) (d::rest) s := by
    intro s hs
    obtain ⟨d, hd⟩ := hnext s hs
    exact ⟨d, [], hQT s hs, hd⟩
  have hprefix : InvariantOrbits.BoundedReturn F (fun s => s ∈ T)
      (fun s => s ∈ Q) ds s₀ := by
    apply (InvariantOrbits.boundedReturn_iff F _ _ ds s₀).mpr
    exact ⟨fun t ht => Or.inr ht, hentry⟩
  obtain ⟨states, digits, hzero, hstates, hrec⟩ :=
    InvariantOrbits.exists_orbit_of_bounded_entry_and_returns F
      (fun s => s ∈ T) (fun s => s ∈ Q) hQT hreturn s₀ ⟨ds, hprefix⟩
  exact ⟨T, hT, states, digits, hzero, hstates, hrec⟩

/-- Normalize the reconstructed marked remainder by its initial value `2c`. -/
def stripScalar (c : ℂ) (s : ℝ × ℝ) : ℂ := stripDecode c s / (2*c)

theorem stripScalar_initial (c : ℂ) (hc : c ≠ 0) :
    stripScalar c (1,2*c.re/‖c‖) = 1 := by
  rw [stripScalar, stripDecode_initial c hc]
  exact div_self (mul_ne_zero (by norm_num) hc)

theorem stripScalar_step (c : ℂ) (hc : c ≠ 0) (d : ℤ) (s : ℝ × ℝ) :
    stripScalar c (StripInvariance.step ‖c‖ c.re d s) =
      c * stripScalar c s - (d:ℂ) := by
  rw [stripScalar, stripDecode_step c hc d s, stripScalar]
  field_simp

theorem stripScalar_continuous (c : ℂ) : Continuous (stripScalar c) := by
  unfold stripScalar stripDecode
  fun_prop

/-- The explicit nearest-digit inequality, plus finite word entry, constructs
an actual restricted integer series vanishing at the reciprocal parameter. -/
theorem strip_entry_hasSum {c : ℂ} (hc : 1 < ‖c‖) (ha : 0 ≤ c.re)
    (h : ℕ) (hroom : ‖c‖^2 + 2*c.re < 2*(h:ℝ)+1)
    (ds : List {d : ℤ // |d| ≤ (h:ℤ)})
    (hentry : StripInvariance.strip h ‖c‖ c.re
      (InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
        StripInvariance.step ‖c‖ c.re d.val) ds (1,2*c.re/‖c‖))) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h:ℤ)) ∧
      HasSum (fun n : ℕ => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  have hc0 : c ≠ 0 := by intro he; norm_num [he] at hc
  have hr : 0 < ‖c‖ := lt_trans zero_lt_one hc
  let Q : Set (ℝ × ℝ) := {s | StripInvariance.strip h ‖c‖ c.re s}
  let K : Set (ℝ × ℝ) :=
    Icc (-StripInvariance.tau h ‖c‖ c.re) (StripInvariance.tau h ‖c‖ c.re) ×ˢ
    Icc (-StripInvariance.sigma h ‖c‖) (StripInvariance.sigma h ‖c‖)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hQK : Q ⊆ K := by
    intro s hs
    exact ⟨abs_le.mp hs.1.le, abs_le.mp hs.2.le⟩
  have hnext : ∀ s ∈ Q, ∃ d : {d : ℤ // |d| ≤ (h:ℤ)},
      StripInvariance.step ‖c‖ c.re d.val s ∈ Q := by
    intro s hs
    obtain ⟨d, hd, hstep⟩ := StripInvariance.strict_strip_step hr ha hroom hs
    exact ⟨⟨d,hd⟩, hstep⟩
  obtain ⟨T, hT, states, digits, hzero, hstates, hstep⟩ :=
    orbit_from_bounded_region_entry
      (fun d : {d : ℤ // |d| ≤ (h:ℤ)} => StripInvariance.step ‖c‖ c.re d.val)
      Q K hK hQK hnext (1,2*c.re/‖c‖) ds hentry
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn (stripScalar_continuous c).continuousOn
  have hrec (n : ℕ) : stripScalar c (states (n+1)) =
      c * stripScalar c (states n) - ((digits n).val : ℂ) := by
    rw [hstep n]
    exact stripScalar_step c hc0 (digits n).val (states n)
  have hd (n : ℕ) : ‖((digits n).val : ℂ)‖ ≤ (h:ℝ) := by
    rw [Complex.norm_intCast]
    exact_mod_cast (digits n).property
  have hs := bounded_complex_orbit_hasSum hc hrec
    (fun n => hB (states n) (hstates n)) hd
  refine ⟨fun n => (digits n).val, fun n => (digits n).property, ?_⟩
  simpa only [hzero, stripScalar_initial c hc0] using hs

/-- The actual strip map has no singularity near any exterior parameter. -/
theorem strip_step_continuousAt (c : ℂ) (hc : c ≠ 0) (d : ℤ) (s : ℝ × ℝ) :
    ContinuousAt (fun q : ℂ × (ℝ × ℝ) =>
      StripInvariance.step ‖q.1‖ q.1.re d q.2) (c,s) := by
  have hr : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => ‖q.1‖) (c,s) :=
    continuous_norm.continuousAt.comp continuousAt_fst
  have ha : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => q.1.re) (c,s) :=
    Complex.continuous_re.continuousAt.comp continuousAt_fst
  have hv : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => q.2.1) (c,s) :=
    continuousAt_fst.comp continuousAt_snd
  have hs : ContinuousAt (fun q : ℂ × (ℝ × ℝ) => q.2.2) (c,s) :=
    continuousAt_snd.comp continuousAt_snd
  have hfirst := (hr.mul hs).sub (continuousAt_const (y := (d:ℝ)))
  have hratio := (ha.const_mul 2).div hr (norm_ne_zero_iff.mpr hc)
  exact hfirst.prodMk ((hratio.mul hfirst).sub (hr.mul hv))

theorem strip_run_continuousAt (c : ℂ) (hc : c ≠ 0) (ds : List ℤ) (s : ℝ × ℝ) :
    ContinuousAt (fun q : ℂ × (ℝ × ℝ) => InvariantOrbits.run
      (StripInvariance.step ‖q.1‖ q.1.re) ds q.2) (c,s) := by
  induction ds generalizing s with
  | nil => exact continuousAt_snd
  | cons d ds ih =>
    have hpair : ContinuousAt (fun q : ℂ × (ℝ × ℝ) =>
        (q.1, StripInvariance.step ‖q.1‖ q.1.re d q.2)) (c,s) :=
      continuousAt_fst.prodMk (strip_step_continuousAt c hc d s)
    exact ContinuousAt.comp (f := fun q : ℂ × (ℝ × ℝ) =>
      (q.1, StripInvariance.step ‖q.1‖ q.1.re d q.2)) (x := (c,s))
      (ih (StripInvariance.step ‖c‖ c.re d s)) hpair

/-- Continuous finite-word traces include the changing initial coordinates. -/
theorem strip_word_continuousAt (c : ℂ) (hc : c ≠ 0) (h : ℕ)
    (ds : List {d : ℤ // |d| ≤ (h:ℤ)}) :
    ContinuousAt (fun q : ℂ => InvariantOrbits.run
      (fun d : {d : ℤ // |d| ≤ (h:ℤ)} => StripInvariance.step ‖q‖ q.re d.val)
      ds (1,2*q.re/‖q‖)) c := by
  simp_rw [run_map]
  have hi : ContinuousAt (fun q : ℂ => ((1:ℝ), 2*q.re/‖q‖)) c :=
    continuousAt_const.prodMk ((Complex.continuous_re.continuousAt.const_mul 2).div
      continuous_norm.continuousAt (norm_ne_zero_iff.mpr hc))
  exact ContinuousAt.comp (f := fun q : ℂ => (q,(1,2*q.re/‖q‖))) (x := c)
    (strip_run_continuousAt c hc (ds.map Subtype.val) (1,2*c.re/‖c‖))
    (continuousAt_id.prodMk hi)

theorem tau_continuousAt (c : ℂ) (hc : c ≠ 0) (h : ℕ) :
    ContinuousAt (fun q : ℂ => StripInvariance.tau h ‖q‖ q.re) c := by
  have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  exact ((continuousAt_const (y := 2*(h:ℝ)+1)).sub
    (Complex.continuous_re.continuousAt.const_mul 2)).div
    ((continuous_norm.continuousAt.pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn))

theorem sigma_continuousAt (c : ℂ) (hc : c ≠ 0) (h : ℕ) :
    ContinuousAt (fun q : ℂ => StripInvariance.sigma h ‖q‖) c := by
  exact (continuousAt_const (y := 2*(h:ℝ)+1)).div
    (continuous_norm.continuousAt.const_mul 2)
    (mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr hc))

/-- The full strict-trace interior criterion for the actual bounded-height
root core. The only geometric assumptions are the explicit numerical threshold
and finite integer-word entry into the displayed open strip. -/
theorem strict_strip_entry_interior_core {c : ℂ} (hc : 1 < ‖c‖) (ha : 0 < c.re)
    (h : ℕ) (hh : 1 ≤ h) (hroom : ‖c‖^2 + 2*c.re < 2*(h:ℝ)+1)
    (ds : List {d : ℤ // |d| ≤ (h:ℤ)})
    (hentry : StripInvariance.strip h ‖c‖ c.re
      (InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
        StripInvariance.step ‖c‖ c.re d.val) ds (1,2*c.re/‖c‖))) :
    c ∈ interior (coreClosure (h:ℤ)) := by
  rw [← GeometricInputs.interior_rootClosure_eq_interior_core]
  apply mem_interior_iff_mem_nhds.mpr
  have hc0 : c ≠ 0 := by intro he; norm_num [he] at hc
  have ht := strip_word_continuousAt c hc0 h ds
  have hv := ht.fst.abs.eventually_lt (tau_continuousAt c hc0 h) hentry.1
  have hs := ht.snd.abs.eventually_lt (sigma_continuousAt c hc0 h) hentry.2
  have hn : ∀ᶠ q : ℂ in 𝓝 c, 1 < ‖q‖ :=
    continuous_norm.continuousAt.eventually (eventually_gt_nhds hc)
  have hp : ∀ᶠ q : ℂ in 𝓝 c, 0 < q.re :=
    Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds ha)
  have hroom' : ∀ᶠ q : ℂ in 𝓝 c, ‖q‖^2 + 2*q.re < 2*(h:ℝ)+1 :=
    ((continuous_norm.continuousAt.pow 2).add
      (Complex.continuous_re.continuousAt.const_mul 2)).eventually_lt_const hroom
  filter_upwards [hv, hs, hn, hp, hroom'] with q hvq hsq hnq hpq hrq
  obtain ⟨d, hd, hdsum⟩ := strip_entry_hasSum hnq hpq.le h hrq ds ⟨hvq,hsq⟩
  have hh' : (1:ℤ) ≤ (h:ℤ) := by exact_mod_cast hh
  exact RootSeries.exterior_series_zero_mem_rootClosure hh' d hd hnq
    (by rw [hdsum.tsum_eq, sub_self])

/-- Concatenating finite words concatenates their actual state dynamics. -/
theorem run_append {S D : Type*} (F : D → S → S) (u v : List D) (s : S) :
    InvariantOrbits.run F (u ++ v) s =
      InvariantOrbits.run F v (InvariantOrbits.run F u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons d u ih => exact ih (F d s)

/-- Weak finite trace inequalities already imply actual core interior:
the proved nearest-digit rule appends at most two admissible digits. -/
theorem closed_strip_entry_interior_core {c : ℂ} (hc : 1 < ‖c‖) (ha : 0 < c.re)
    (h : ℕ) (hh : 1 ≤ h) (hroom : ‖c‖^2 + 2*c.re < 2*(h:ℝ)+1)
    (ds : List {d : ℤ // |d| ≤ (h:ℤ)})
    (hV : |(InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
      StripInvariance.step ‖c‖ c.re d.val) ds (1,2*c.re/‖c‖)).1| ≤
      StripInvariance.tau h ‖c‖ c.re)
    (hS : |(InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
      StripInvariance.step ‖c‖ c.re d.val) ds (1,2*c.re/‖c‖)).2| ≤
      StripInvariance.sigma h ‖c‖) :
    c ∈ interior (coreClosure (h:ℤ)) := by
  obtain ⟨d, e, hd, he, hopen⟩ := StripInvariance.closed_strip_two_step
    (lt_trans zero_lt_one hc) ha.le hroom hV hS
  apply strict_strip_entry_interior_core hc ha h hh hroom
    (ds ++ [⟨d,hd⟩, ⟨e,he⟩])
  simpa only [run_append, InvariantOrbits.run] using hopen

/-- The real jet coordinates `(P,V)` become the trace coordinates `(V,P+V)`. -/
def jetToStrip (s : ℝ × ℝ) : ℝ × ℝ := (s.2, s.1+s.2)

theorem real_jet_to_strip_step (x : ℝ) (hx : x ≠ 0) (d : ℤ) (s : ℝ × ℝ) :
    jetToStrip (InvariantOrbits.realStep x (d:ℝ) s) =
      StripInvariance.step x x d (jetToStrip s) := by
  apply Prod.ext <;> simp only [jetToStrip, InvariantOrbits.realStep, StripInvariance.step]
  · ring
  · field_simp
    ring

/-- The coordinate identification holds for every finite integer word. -/
theorem run_real_jet_to_strip {D : Type*} (digit : D → ℤ)
    (x : ℝ) (hx : x ≠ 0) (ds : List D) (s : ℝ × ℝ) :
    jetToStrip (InvariantOrbits.run
      (fun d => InvariantOrbits.realStep x (digit d : ℝ)) ds s) =
    InvariantOrbits.run (fun d => StripInvariance.step x x (digit d)) ds (jetToStrip s) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [InvariantOrbits.run]
    rw [← real_jet_to_strip_step x hx (digit d) s]
    exact ih (InvariantOrbits.realStep x (digit d:ℝ) s)

/-- Certificate-ready real form of the nearest-digit interior criterion.
The finite word is evaluated in the paper's actual `(P,V)` recurrence. -/
theorem real_jet_trace_entry_interior_core {x : ℝ} (hx : 1 < x)
    (h : ℕ) (hh : 1 ≤ h) (hroom : x^2 + 2*x < 2*(h:ℝ)+1)
    (ds : List {d : ℤ // |d| ≤ (h:ℤ)})
    (hV : |(InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
      InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).2| ≤ StripInvariance.tau h x x)
    (hS : |(InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
      InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).1 +
      (InvariantOrbits.run (fun d : {d : ℤ // |d| ≤ (h:ℤ)} =>
      InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)).2| ≤ StripInvariance.sigma h x) :
    (x:ℂ) ∈ interior (coreClosure (h:ℤ)) := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hnorm : ‖(x:ℂ)‖ = x := by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
  have hdiv : 2*x/x = 2 := by field_simp
  have htrace : InvariantOrbits.run
      (fun d : {d : ℤ // |d| ≤ (h:ℤ)} => StripInvariance.step ‖(x:ℂ)‖ (x:ℂ).re d.val)
      ds (1,2*(x:ℂ).re/‖(x:ℂ)‖) =
      jetToStrip (InvariantOrbits.run
        (fun d : {d : ℤ // |d| ≤ (h:ℤ)} => InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)) := by
    simpa only [hnorm, Complex.ofReal_re, hdiv, jetToStrip, one_add_one_eq_two] using
      (run_real_jet_to_strip (fun d : {d : ℤ // |d| ≤ (h:ℤ)} => d.val) x hx0.ne' ds (1,1)).symm
  refine closed_strip_entry_interior_core (by rwa [hnorm]) (by simpa using hx0)
    h hh (by simpa only [hnorm, Complex.ofReal_re] using hroom) ds ?_ ?_
  · rw [htrace]
    simpa only [jetToStrip, hnorm, Complex.ofReal_re] using hV
  · rw [htrace]
    simpa only [jetToStrip, hnorm, Complex.ofReal_re] using hS

end ArithmeticTopology.ParameterPersistence

#print axioms ArithmeticTopology.ParameterPersistence.jetStep_real
#print axioms ArithmeticTopology.ParameterPersistence.decode_unit
#print axioms ArithmeticTopology.ParameterPersistence.decode_step
#print axioms ArithmeticTopology.ParameterPersistence.jetStep_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.decode_continuous
#print axioms ArithmeticTopology.ParameterPersistence.word_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.compact_strict_return_persists
#print axioms ArithmeticTopology.ParameterPersistence.complex_finite_tail
#print axioms ArithmeticTopology.ParameterPersistence.bounded_complex_orbit_hasSum
#print axioms ArithmeticTopology.ParameterPersistence.orbit_from_compact_entry
#print axioms ArithmeticTopology.ParameterPersistence.run_map
#print axioms ArithmeticTopology.ParameterPersistence.compact_jet_entry_hasSum
#print axioms ArithmeticTopology.ParameterPersistence.bounded_word_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.strict_jet_control_persists
#print axioms ArithmeticTopology.ParameterPersistence.strict_real_jet_control_persists
#print axioms ArithmeticTopology.ParameterPersistence.strict_real_jet_control_interior
#print axioms ArithmeticTopology.ParameterPersistence.stripDecode_initial
#print axioms ArithmeticTopology.ParameterPersistence.stripDecode_step
#print axioms ArithmeticTopology.ParameterPersistence.square_buffer_interior
#print axioms ArithmeticTopology.ParameterPersistence.buffered_real_control_interior_core
#print axioms ArithmeticTopology.ParameterPersistence.orbit_from_bounded_region_entry
#print axioms ArithmeticTopology.ParameterPersistence.stripScalar_initial
#print axioms ArithmeticTopology.ParameterPersistence.stripScalar_step
#print axioms ArithmeticTopology.ParameterPersistence.stripScalar_continuous
#print axioms ArithmeticTopology.ParameterPersistence.strip_entry_hasSum
#print axioms ArithmeticTopology.ParameterPersistence.strip_step_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.strip_run_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.strip_word_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.tau_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.sigma_continuousAt
#print axioms ArithmeticTopology.ParameterPersistence.strict_strip_entry_interior_core
#print axioms ArithmeticTopology.ParameterPersistence.run_append
#print axioms ArithmeticTopology.ParameterPersistence.closed_strip_entry_interior_core
#print axioms ArithmeticTopology.ParameterPersistence.real_jet_to_strip_step
#print axioms ArithmeticTopology.ParameterPersistence.run_real_jet_to_strip
#print axioms ArithmeticTopology.ParameterPersistence.real_jet_trace_entry_interior_core
