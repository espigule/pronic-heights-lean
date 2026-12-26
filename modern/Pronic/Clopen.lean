import Mathlib.Analysis.Complex.AbsMax
import Pronic.Blocks
import Pronic.Statements

/-!
# Roots of polynomials and zeros of series near a reference

This file connects the core `𝒞_h` with the qualifying zeros of integer sequences (Lemma 4.1 of the
paper). A nonreal root in the unit disk of a polynomial of height at most `h` is a qualifying zero of
a sequence with positive constant coefficient (`exists_seq_of_root`), and a zero of a finite sequence
is a root (`root_of_seq`). The qualifying zeros near `t` of the series close to a reference are close
to `t` (`Ref.localize`), and a series close to a reference that is positive on the real line near `t`
gives nonreal roots near `t` (`Ref.exists_nonreal`).
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Filter Topology Set Polynomial
open scoped ComplexConjugate

namespace Pronic.Cascade

noncomputable section

/-! ### Roots of polynomials and sequences -/

theorem bdd_zero {B : ℤ} (hB : 0 ≤ B) : Bdd B (fun _ => 0) := fun _ => by simpa using hB

/-- A nonreal root in the unit disk of a polynomial of height at most `h` is a qualifying zero of an
integer series with positive constant coefficient. -/
theorem exists_seq_of_root {H : ℕ} {z : ℂ} (hz : z ∈ Spec.R H) (hi : z.im ≠ 0) (hz1 : ‖z‖ < 1) :
    ∃ c : ℕ → ℤ, Bdd H c ∧ 1 ≤ c 0 ∧ Q c z := by
  obtain ⟨p, hp0, hpH, hpz⟩ := hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hi
  set d : ℕ → ℤ := fun n => p.coeff n with hd
  have hdB : Bdd H d := hpH
  have hval : val d z = 0 := by
    rw [← hpz, eval₂_eq_sum_range]
    unfold val
    rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
    · exact Finset.sum_congr rfl fun n _ => by simp [hd]
    · intro n hn
      have : p.natDegree < n := by simpa [Nat.lt_succ_iff] using hn
      simp [hd, coeff_eq_zero_of_natDegree_lt this]
  set v := p.natTrailingDegree with hv
  have h1 : ∀ i < v, d i = (fun _ => (0 : ℤ)) i := fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi
  have hB0 : (0 : ℤ) ≤ H := by positivity
  have h2 := val_sub_shift hdB (bdd_zero hB0) h1 hz1
  have h3 : val (fun _ => (0 : ℤ)) z = 0 := by simp [val]
  rw [hval, h3, sub_zero] at h2
  have h4 : val (fun i => d (i + v) - 0) z = 0 :=
    (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ hz0)
  simp only [sub_zero] at h4
  have h5 : d v ≠ 0 := by
    have := mt trailingCoeff_eq_zero.1 hp0
    exact this
  rcases lt_or_gt_of_ne h5 with h6 | h6
  · refine ⟨fun i => -d (i + v), fun i => by rw [abs_neg]; exact hdB _, ?_, ?_⟩
    · show 1 ≤ -d (0 + v)
      rw [zero_add]; omega
    · refine Q_of_nonreal (B := H) (fun i => by rw [abs_neg]; exact hdB _) hz1 hi ?_
      have : val (fun i => -d (i + v)) z = -val (fun i => d (i + v)) z := by
        unfold val
        rw [← tsum_neg]
        exact tsum_congr fun n => by push_cast; ring
      rw [this, h4, neg_zero]
  · refine ⟨fun i => d (i + v), fun i => hdB _, ?_, ?_⟩
    · show 1 ≤ d (0 + v)
      rw [zero_add]; omega
    · exact Q_of_nonreal (B := H) (fun i => hdB _) hz1 hi h4

/-- A zero of a finitely supported sequence is a root of a polynomial. -/
theorem root_of_seq {H : ℕ} {c : ℕ → ℤ} (hc : Bdd H c) (hc0 : 1 ≤ c 0) {M : ℕ}
    (hM : ∀ n, M < n → c n = 0) {z : ℂ} (hz : val c z = 0) : z ∈ Spec.R H := by
  set p : ℤ[X] := ∑ n ∈ Finset.range (M + 1), monomial n (c n) with hp
  have hcoeff : ∀ k, p.coeff k = c k := fun k => by
    have h1 : p.coeff k = ∑ n ∈ Finset.range (M + 1), (monomial n (c n)).coeff k := by
      simpa only [lcoeff_apply, hp] using
        map_sum (lcoeff ℤ k) (fun n => monomial n (c n)) (Finset.range (M + 1))
    have h2 : ∀ n, n ≠ k → (monomial n (c n)).coeff k = 0 := fun n hn =>
      coeff_monomial_of_ne (c n) (by first | exact hn | exact hn.symm)
    rw [h1, Finset.sum_eq_single k (fun n _ hn => h2 n hn) fun h => ?_]
    · exact coeff_monomial_same _ _
    · rw [Finset.mem_range] at h
      rw [coeff_monomial_same, hM k (by omega)]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro h
    have := hcoeff 0
    rw [h, coeff_zero] at this
    omega
  · intro k
    rw [hcoeff]
    exact hc k
  · have h1 : p.eval₂ (Int.castRingHom ℂ) z =
        ∑ n ∈ Finset.range (M + 1), (monomial n (c n)).eval₂ (Int.castRingHom ℂ) z := by
      rw [hp]; exact map_sum (eval₂RingHom (Int.castRingHom ℂ) z) (fun n => monomial n (c n)) _
    rw [← hz, h1]
    unfold val
    rw [tsum_eq_sum (s := Finset.range (M + 1))]
    · exact Finset.sum_congr rfl fun n _ => by simp
    · intro n hn
      have : M < n := by simpa [Nat.lt_succ_iff] using hn
      simp [hM n this]

/-! ### Cylinders -/

/-- A property that holds near `a` holds for all sequences that agree with `a` long enough. -/
theorem exists_cylinder {a : ℕ → ℤ} {P : (ℕ → ℤ) → Prop} (h : ∀ᶠ c in 𝓝 a, P c) :
    ∃ n, ∀ c : ℕ → ℤ, (∀ i < n, c i = a i) → P c := by
  by_contra hcon
  simp only [not_exists, not_forall, exists_prop] at hcon
  choose c hc1 hc2 using hcon
  have : Tendsto c atTop (𝓝 a) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n hn using (hc1 n i hn).symm
  obtain ⟨n, hn⟩ := (this.eventually h).exists
  exact hc2 n hn

variable {m : ℤ} {a : ℕ → ℤ} {t ρ : ℝ} {H : ℕ}

theorem eventually_rval_pos {h : ℤ} {c : ℕ → ℤ} (hc : Bdd h c) {K : Set ℝ} (hK : IsCompact K)
    (hK1 : ∀ s ∈ K, 0 < s ∧ s < 1) (hpos : ∀ s ∈ K, 0 < rval c s) :
    ∀ᶠ c' in 𝓝 c, Bdd h c' → ∀ s ∈ K, 0 < rval c' s := by
  have := hK.eventually_forall_of_forall_eventually (x₀ := c)
    (P := fun c' s => Bdd h c' → 0 < (val c' (s : ℂ)).re) ?_
  · filter_upwards [this] with c' hc' hb s hs
    rw [rval_eq_re]
    exact hc' s hs hb
  · intro s hs
    obtain ⟨h0, h1⟩ := hK1 s hs
    have hn : ‖(s : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
    set l := 𝓝 ((c, s) : (ℕ → ℤ) × ℝ) ⊓ 𝓟 {p | Bdd h p.1}
    have hmono : l ≤ 𝓝 (c, s) := inf_le_left
    have t1 : Tendsto (fun p : (ℕ → ℤ) × ℝ => ((p.2 : ℝ) : ℂ)) l (𝓝 (s : ℂ)) :=
      ((Complex.continuous_ofReal.comp continuous_snd).tendsto (c, s)).mono_left hmono
    have t2 : Tendsto (fun p : (ℕ → ℤ) × ℝ => p.1) l (𝓝 c) :=
      (continuous_fst.tendsto (c, s)).mono_left hmono
    have hS : ∀ᶠ p in l, Bdd h p.1 := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have v := (Complex.continuous_re.tendsto _).comp (tendsto_val hn hc t1 t2 hS)
    have hp := hpos s hs
    rw [rval_eq_re] at hp
    exact eventually_inf_principal.1 (v.eventually (lt_mem_nhds hp))

/-! ### Localization -/

/-- The reference has no zero near `t` other than `t`. -/
theorem Ref.val_ne {h : ℤ} (R : Ref h m a t) (P : Radius h m t ρ) {z : ℂ} (hz : ‖z - t‖ ≤ ρ)
    (hne : z ≠ t) : val a z ≠ 0 := by
  intro h0
  have ha0 : 1 ≤ a 0 := by rw [R.a0]
  have hρ := P.pos
  by_cases hi : z.im = 0
  · -- a real zero
    have hzr : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hi]
    have h1 : |z.re - t| ≤ ρ := by
      have : ((z.re - t : ℝ) : ℂ) = z - t := by push_cast; rw [hzr]
      rw [← this, Complex.norm_real, Real.norm_eq_abs] at hz
      exact hz
    have h2 := P.rval_pos R.bdd ha0 (z := (t : ℂ)) (by simpa using hρ.le) R.qual h1
      (by rw [hzr]; exact hne)
    rw [← hzr, val_ofReal] at h0
    have : rval a z.re = 0 := by exact_mod_cast h0
    linarith
  · have hQ := Q_of_nonreal R.bdd (P.norm_lt hz) hi h0
    have h2 := P.rval_pos R.bdd ha0 hz hQ (s := t) (by simpa using hρ.le) hne.symm
    rw [R.zero] at h2
    exact lt_irrefl _ h2

/-- The qualifying zeros near `t` of the series close to the reference are close to `t`. -/
theorem Ref.localize {h : ℤ} (R : Ref h m a t) (P : Radius h m t ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, ∀ c, (∀ i < n, c i = a i) → Bdd h c → ∀ z : ℂ, ‖z - t‖ ≤ ρ → Q c z → ‖z - t‖ < ε := by
  have hK : IsCompact (Metric.closedBall (t : ℂ) ρ ∩ (Metric.ball (t : ℂ) ε)ᶜ) :=
    (isCompact_closedBall _ _).inter_right Metric.isOpen_ball.isClosed_compl
  have := hK.eventually_forall_of_forall_eventually (x₀ := a)
    (P := fun c z => Bdd h c → ¬ Q c z) ?_
  · obtain ⟨n, hn⟩ := exists_cylinder this
    refine ⟨n, fun c hc hb z hz hQ => ?_⟩
    by_contra hcon
    refine hn c hc z ⟨?_, ?_⟩ hb hQ
    · rwa [Metric.mem_closedBall, dist_eq_norm]
    · rwa [mem_compl_iff, Metric.mem_ball, dist_eq_norm]
  · rintro z ⟨hz1, hz2⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz1
    have hne : z ≠ t := by
      rintro rfl
      exact hz2 (Metric.mem_ball_self hε)
    have h1 : ¬ Q a z := fun hQ => R.val_ne P hz1 hne hQ.1
    have h2 := eventually_not_Q (P.norm_lt hz1) R.bdd h1
    have h3 : Tendsto (fun p : (ℕ → ℤ) × ℂ => ((p.2, p.1) : ℂ × (ℕ → ℤ))) (𝓝 (a, z)) (𝓝 (z, a)) :=
      Continuous.tendsto (by fun_prop) (a, z)
    exact h3.eventually h2

/-! ### Zeros near `t` -/

theorem differentiableOn_val {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    DifferentiableOn ℂ (val c) (Metric.ball 0 r) := by
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_u0 B hr0 hr1) (fun n => ?_)
    Metric.isOpen_ball fun n w hw => ?_
  · exact ((differentiable_id.pow n).const_mul _).differentiableOn
  · rw [Metric.mem_ball, dist_zero_right] at hw
    exact norm_term hc n (by rw [norm_pow]; gcongr)

/-- Series close to the reference have a zero close to `t`. -/
theorem Ref.exists_zero {h : ℤ} (R : Ref h m a t) (P : Radius h m t ρ) {ε : ℝ} (hε : 0 < ε)
    (hερ : ε ≤ ρ) :
    ∃ n, ∀ c, (∀ i < n, c i = a i) → Bdd h c → ∃ z : ℂ, ‖z - t‖ ≤ ε ∧ val c z = 0 := by
  have hS : IsCompact (Metric.sphere (t : ℂ) ε) := isCompact_sphere _ _
  have ht1 := P.lt1
  have ht0 := R.t0
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hball : ∀ z : ℂ, ‖z - t‖ ≤ ε → ‖z‖ < 1 := fun z hz => P.norm_lt (hz.trans hερ)
  -- the minimum of `|a|` on the circle
  have hcont : ContinuousOn (val a) (Metric.sphere (t : ℂ) ε) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    obtain ⟨r, hr1, hr2⟩ := exists_between (hball z hz.le)
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr1
    exact ((differentiableOn_val R.bdd hr0 hr2).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))).continuousAt.continuousWithinAt
  obtain ⟨w, hw, hwmin⟩ := hS.exists_isMinOn (NormedSpace.sphere_nonempty.2 hε.le) hcont.norm
  have hμ : 0 < ‖val a w‖ := by
    rw [mem_sphere_iff_norm] at hw
    refine norm_pos_iff.2 (R.val_ne P (hw.le.trans hερ) ?_)
    rintro rfl
    simp at hw
    linarith
  set μ := ‖val a w‖ with hμdef
  have e1 := hS.eventually_forall_of_forall_eventually (x₀ := a)
    (P := fun c z => Bdd h c → μ / 2 < ‖val c z‖) (fun z hz => by
      have hz' := hz
      rw [mem_sphere_iff_norm] at hz'
      set l := 𝓝 ((a, z) : (ℕ → ℤ) × ℂ) ⊓ 𝓟 {p | Bdd h p.1}
      have hmono : l ≤ 𝓝 (a, z) := inf_le_left
      have t1 : Tendsto (fun p : (ℕ → ℤ) × ℂ => p.2) l (𝓝 z) :=
        (continuous_snd.tendsto (a, z)).mono_left hmono
      have t2 : Tendsto (fun p : (ℕ → ℤ) × ℂ => p.1) l (𝓝 a) :=
        (continuous_fst.tendsto (a, z)).mono_left hmono
      have hSS : ∀ᶠ p in l, Bdd h p.1 := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
      have v := (tendsto_val (hball z hz'.le) R.bdd t1 t2 hSS).norm
      have : μ / 2 < ‖val a z‖ := by
        have := hwmin hz
        have h3 : ‖val a w‖ ≤ ‖val a z‖ := this
        linarith
      exact eventually_inf_principal.1 (v.eventually (lt_mem_nhds this)))
  have e2 : ∀ᶠ c in 𝓝 a, Bdd h c → ‖val c t‖ < μ / 2 := by
    set l := 𝓝 a ⊓ 𝓟 {c | Bdd h c}
    have hSS : ∀ᶠ c in l, Bdd h c := eventually_inf_principal.2 (Eventually.of_forall fun _ h => h)
    have v := (tendsto_val (l := l) (f := fun _ => (t : ℂ)) (g := fun c => c) R.norm_t R.bdd
      tendsto_const_nhds inf_le_left hSS).norm
    rw [R.qual.1, norm_zero] at v
    exact eventually_inf_principal.1 (v.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨n, hn⟩ := exists_cylinder (e1.and e2)
  refine ⟨n, fun c hc hb => ?_⟩
  obtain ⟨h1, h2⟩ := hn c hc
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  -- otherwise `1/c` is holomorphic and violates the maximum principle
  have hcl : closure (Metric.ball (t : ℂ) ε) = Metric.closedBall (t : ℂ) ε := closure_ball _ hε.ne'
  have hd : DiffContOnCl ℂ (val c) (Metric.ball (t : ℂ) ε) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [hcl]
    obtain ⟨r, hr1, hr2⟩ := exists_between (show t + ε < 1 by linarith)
    refine (differentiableOn_val hb (by linarith) hr2).mono fun z hz => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z‖ = ‖(z - t) + t‖ := by ring_nf
      _ ≤ ‖z - t‖ + ‖(t : ℂ)‖ := norm_add_le _ _
      _ < r := by rw [hnt]; linarith
  have hinv := hd.inv fun z hz => by
    rw [hcl, Metric.mem_closedBall, dist_eq_norm] at hz
    exact hcon z hz
  have h3 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hinv
    (C := (μ / 2)⁻¹) (fun z hz => by
      rw [frontier_ball _ hε.ne'] at hz
      rw [Pi.inv_apply, norm_inv]
      exact inv_anti₀ (by linarith) (h1 z hz hb).le) (subset_closure (Metric.mem_ball_self hε))
  rw [Pi.inv_apply, norm_inv] at h3
  have h4 : 0 < ‖val c t‖ := norm_pos_iff.2 (hcon t (by simpa using hε.le))
  have h5 := (inv_le_inv₀ h4 (by linarith)).1 h3
  linarith [h2 hb]

/-- The sequence `c`, cut off after the index `M`. -/
def cut (c : ℕ → ℤ) (M : ℕ) : ℕ → ℤ := fun i => if i ≤ M then c i else 0

theorem cut_of_le (c : ℕ → ℤ) {M i : ℕ} (hi : i ≤ M) : cut c M i = c i := by simp [cut, hi]

theorem cut_of_lt (c : ℕ → ℤ) {M i : ℕ} (hi : M < i) : cut c M i = 0 := by simp [cut, not_le.2 hi]

theorem Bdd.cut {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) (M : ℕ) : Bdd B (cut c M) := fun i => by
  rcases le_or_gt i M with hi | hi
  · rw [cut_of_le c hi]; exact hc i
  · rw [cut_of_lt c hi, abs_zero]; exact (abs_nonneg _).trans (hc 0)

/-- A series close to the reference that is positive on the real line near `t` has, after truncation at any
sufficiently high degree, a nonreal zero near `t`. -/
theorem Ref.exists_nonreal_cut {h : ℤ} (R : Ref h m a t) (P : Radius h m t ρ) {ε : ℝ} (hε : 0 < ε)
    (hερ : ε ≤ ρ) : ∃ n₁, ∀ c, (∀ i < n₁, c i = a i) → Bdd h c →
      (∀ s : ℝ, |s - t| ≤ ε → 0 < rval c s) →
      ∃ n₂, ∀ M, n₂ ≤ M → ∃ z : ℂ, z.im ≠ 0 ∧ ‖z - t‖ ≤ ε ∧ val (cut c M) z = 0 := by
  obtain ⟨n₁, hn₁⟩ := R.exists_zero P hε hερ
  refine ⟨n₁, fun c hc hb hpos => ?_⟩
  have hK1 : ∀ s ∈ Icc (t - ε) (t + ε), |s - t| ≤ ε := fun s hs => by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  obtain ⟨n₂, hn₂⟩ := exists_cylinder (eventually_rval_pos hb (K := Icc (t - ε) (t + ε)) isCompact_Icc
    (fun s hs => P.real ((hK1 s hs).trans hερ)) fun s hs => hpos s (hK1 s hs))
  refine ⟨max n₁ n₂, fun M hM => ?_⟩
  have hM1 : n₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : n₂ ≤ M := (le_max_right _ _).trans hM
  obtain ⟨z, hz, hz0⟩ := hn₁ (cut c M) (fun i hi => by rw [cut_of_le c (by omega)]; exact hc i hi)
    (hb.cut M)
  have hpos' := hn₂ (cut c M) (fun i hi => cut_of_le c (by omega)) (hb.cut M)
  refine ⟨z, fun hi => ?_, hz, hz0⟩
  have hzr : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hi]
  have h1 : |z.re - t| ≤ ε := by
    have : ((z.re - t : ℝ) : ℂ) = z - t := by push_cast; rw [hzr]
    rw [← this, Complex.norm_real, Real.norm_eq_abs] at hz
    exact hz
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 := hpos' z.re ⟨by linarith, by linarith⟩
  rw [← hzr, val_ofReal] at hz0
  have : rval (cut c M) z.re = 0 := by exact_mod_cast hz0
  linarith

/-- The same zero belongs to the core. -/
theorem Ref.exists_nonreal {R : Ref H m a t} (P : Radius H m t ρ) {ε : ℝ} (hε : 0 < ε) (hερ : ε ≤ ρ) :
    ∃ n₁, ∀ c, (∀ i < n₁, c i = a i) → Bdd H c → 1 ≤ c 0 → (∀ s : ℝ, |s - t| ≤ ε → 0 < rval c s) →
      ∀ n, ∃ (c' : ℕ → ℤ) (z : ℂ), Bdd H c' ∧ 1 ≤ c' 0 ∧ (∀ i < n, c' i = c i) ∧ z.im ≠ 0 ∧
        ‖z - t‖ ≤ ε ∧ z ∈ Spec.R H ∧ Q c' z := by
  obtain ⟨n₁, hn₁⟩ := R.exists_nonreal_cut P hε hερ
  refine ⟨n₁, fun c hc hb hc0 hpos n => ?_⟩
  obtain ⟨n₂, hn₂⟩ := hn₁ c hc hb hpos
  obtain ⟨z, hi, hz, hz0⟩ := hn₂ (max n₂ n) (le_max_left _ _)
  have hc0' : 1 ≤ cut c (max n₂ n) 0 := by rw [cut_of_le c (Nat.zero_le _)]; exact hc0
  exact ⟨cut c (max n₂ n), z, hb.cut _, hc0',
    fun i hi => cut_of_le c (hi.le.trans (le_max_right _ _)), hi, hz,
    root_of_seq (M := max n₂ n) (hb.cut _) hc0' (fun i hi => cut_of_lt c hi) hz0,
    Q_of_nonreal (hb.cut _) (P.norm_lt (hz.trans hερ)) hi hz0⟩

end

end Pronic.Cascade
