import Mathlib.Analysis.Analytic.IsolatedZeros
import Pronic.ActiveTraces

/-!
# Real double zeros: the universal bound and the inactive points

`lemma_2_6` (Lemma 2.6 of the paper): the points of `𝒜_h` are double zeros; every double zero `t ∈ 𝒟_h`
satisfies `t⁻¹ ≤ 1 + √h`, with equality only for the series `(1 - t⁻¹ z)² / (1 - z)`.

`lemma_2_7` (Lemma 2.7): a double zero that is not in `𝒜_h` is an isolated point of `𝒟_h`; `𝒟_h ⊆ 𝒜_{h+1}`;
`𝒟_h ∖ 𝒜_h` is countable; an interval of double zeros lies in `𝒜_h`, with its endpoints in `(0,1)`.

The proof that inactive points are isolated uses that a series `c` with an inactive double zero `t` ends with a
constant digit `± h` (`inactive_tail`). Let `x ≠ t` be a double zero, close to `t`, of an admissible series `c'`
that agrees with `c` in all degrees below a large `k` and not in degree `k`. All later digits of `c - c'` have the
same sign. So `|c(x)| ≥ x^k`, while `|c'(x)|`, the derivative, is at most a constant times `k x^k`. This is
impossible next to a multiple zero of `c`, where the value is much smaller than the derivative
(`exists_order`).
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Filter Topology Set

namespace Pronic.Cascade

noncomputable section

variable {B : ℤ} {c : ℕ → ℤ} {t : ℝ} {H : ℕ}

/-! ### The universal bound -/

/-- Subtract the value equation from the weighted derivative equation. -/
theorem hasSum_double (hc : Bdd B c) (hc0 : c 0 = 1) (h0 : 0 < t) (h1 : t < 1) (hv : rval c t = 0)
    (hd : rder c t = 0) : HasSum (fun n : ℕ => ((n : ℝ) + 1) * (c (n + 2) : ℝ) * t ^ (n + 2)) 1 := by
  have h2 := (summable_rder hc h0 h1).hasSum.sub (summable_rval hc h0 h1).hasSum
  have h3 : ∑' n : ℕ, (n : ℝ) * (c n : ℝ) * t ^ n = 0 := hd
  have h4 : ∑' n : ℕ, (c n : ℝ) * t ^ n = 0 := hv
  rw [h3, h4, sub_zero] at h2
  have h5 := (hasSum_nat_add_iff' 2).2 h2
  have e : (0 : ℝ) - ∑ i ∈ Finset.range 2, ((i : ℝ) * (c i : ℝ) * t ^ i - (c i : ℝ) * t ^ i) = 1 := by
    simp [Finset.sum_range_succ, hc0]
  rw [e] at h5
  convert h5 using 1
  ext n
  push_cast
  ring

/-- The same sum with the digits counted down from `h`. All its terms are nonnegative. -/
theorem hasSum_corner (hc : Bdd H c) (hc0 : c 0 = 1) (h0 : 0 < t) (h1 : t < 1) (hv : rval c t = 0)
    (hd : rder c t = 0) : HasSum (fun n : ℕ => ((n : ℝ) + 1) * ((H : ℝ) - (c (n + 2) : ℝ)) * t ^ (n + 2))
      ((H : ℝ) * t ^ 2 / (1 - t) ^ 2 - 1) := by
  have h2 := ((hasSum_succ_geom h0 h1).mul_left ((H : ℝ) * t ^ 2)).sub (hasSum_double hc hc0 h0 h1 hv hd)
  rw [mul_one_div] at h2
  convert h2 using 1
  ext n
  ring

theorem corner_nonneg (hc : Bdd H c) (h0 : 0 < t) (n : ℕ) :
    0 ≤ ((n : ℝ) + 1) * ((H : ℝ) - (c (n + 2) : ℝ)) * t ^ (n + 2) := by
  have h2 : (c (n + 2) : ℝ) ≤ H := by exact_mod_cast (abs_le.1 (hc (n + 2))).2
  have h3 : 0 ≤ (H : ℝ) - (c (n + 2) : ℝ) := by linarith
  positivity

theorem inv_le_of_double (hc : Bdd H c) (hc0 : c 0 = 1) (h0 : 0 < t) (h1 : t < 1) (hv : rval c t = 0)
    (hd : rder c t = 0) : (t⁻¹ - 1) ^ 2 ≤ H ∧ ((t⁻¹ - 1) ^ 2 = H → ∀ n, c (n + 2) = H) := by
  have h2 := hasSum_corner hc hc0 h0 h1 hv hd
  have h3 : 0 < 1 - t := by linarith
  have e : (H : ℝ) * t ^ 2 / (1 - t) ^ 2 - 1 = ((H : ℝ) - (t⁻¹ - 1) ^ 2) * (t ^ 2 / (1 - t) ^ 2) := by
    field_simp <;> ring
  have h4 : 0 < t ^ 2 / (1 - t) ^ 2 := by positivity
  rw [e] at h2
  constructor
  · have h5 := HasSum.nonneg (corner_nonneg hc h0) h2
    have h6 := nonneg_of_mul_nonneg_left h5 h4
    linarith
  · intro h5 n
    rw [h5, sub_self, zero_mul] at h2
    have h6 := congrFun ((hasSum_zero_iff_of_nonneg (corner_nonneg hc h0)).1 h2) n
    have h7 : ((n : ℝ) + 1) * t ^ (n + 2) ≠ 0 := by positivity
    have h8 : ((n : ℝ) + 1) * t ^ (n + 2) * ((H : ℝ) - (c (n + 2) : ℝ)) = 0 := by
      have h9 : ((n : ℝ) + 1) * ((H : ℝ) - (c (n + 2) : ℝ)) * t ^ (n + 2) = 0 := h6
      linarith
    have h9 := (mul_eq_zero.1 h8).resolve_left h7
    have : (c (n + 2) : ℝ) = H := by linarith
    exact_mod_cast this

/-- The value of a series whose digits from the second one on are equal to `h`. -/
theorem val_of_tail (hc : Bdd H c) (hc0 : c 0 = 1) (htail : ∀ n, c (n + 2) = H) {z : ℂ} (hz : ‖z‖ < 1) :
    val c z = 1 + (c 1 : ℂ) * z + (H : ℂ) * z ^ 2 / (1 - z) := by
  have h2 := (summable_val hc hz).sum_add_tsum_nat_add 2
  have h3 := (hasSum_geometric_of_norm_lt_one hz).mul_left ((H : ℂ) * z ^ 2)
  have h4 : ∑' n : ℕ, (c (n + 2) : ℂ) * z ^ (n + 2) = (H : ℂ) * z ^ 2 / (1 - z) := by
    rw [div_eq_mul_inv, ← h3.tsum_eq]
    refine tsum_congr fun n => ?_
    rw [htail n]
    push_cast
    ring
  unfold val
  rw [← h2, h4]
  simp [Finset.sum_range_succ, hc0]

/-! ### A multiple zero: the value is much smaller than the derivative -/

-- the lemma of Mathlib that is used here has different names in the two versions
set_option linter.deprecated false in
/-- Near a zero `t` of order `ν + 2` one has `|c(x)|^(ν+1) ≤ κ |x c'(x)|^(ν+2)`. -/
theorem exists_order (hc : Bdd B c) (hc0 : c 0 ≠ 0) (h0 : 0 < t) (h1 : t < 1) (hv : rval c t = 0)
    (hd : rder c t = 0) : ∃ (ν : ℕ) (κ : ℝ), 0 < κ ∧ ∀ᶠ x : ℝ in 𝓝 t, x ≠ t →
      rval c x ≠ 0 ∧ |rval c x| ^ (ν + 1) ≤ κ * |rder c x| ^ (ν + 2) := by
  obtain ⟨r, hr1, hr2⟩ := exists_between h1
  have hr0 : 0 < r := by linarith
  have hdiff := differentiableOn_val hc hr0 hr2
  have htb : (t : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]; exact hr1
  have han : AnalyticOnNhd ℂ (val c) (Metric.ball (0 : ℂ) r) := hdiff.analyticOnNhd Metric.isOpen_ball
  have hne : ¬ ∀ᶠ z in 𝓝 (t : ℂ), val c z = 0 := by
    intro h
    have h2 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected htb h
    have h3 : val c 0 = 0 := h2 (Metric.mem_ball_self hr0)
    have h4 : val c 0 = c 0 := by
      unfold val
      rw [tsum_eq_single 0 fun n hn => by simp [hn]]
      simp
    rw [h4] at h3
    exact hc0 (by exact_mod_cast h3)
  obtain ⟨n, g, hg, hg0, hfg⟩ := (han _ htb).exists_eventuallyEq_pow_smul_nonzero_iff.2 hne
  simp only [smul_eq_mul] at hfg
  -- the derivative
  have hder : ∀ᶠ z in 𝓝 (t : ℂ), deriv (val c) z =
      (n : ℂ) * (z - t) ^ (n - 1) * g z + (z - t) ^ n * deriv g z := by
    filter_upwards [hfg.eventually_nhds, hg.eventually_analyticAt] with z hz hgz
    have h2 : val c =ᶠ[𝓝 z] fun w => (w - t) ^ n * g w := hz
    rw [h2.deriv_eq]
    have h3 : HasDerivAt (fun w : ℂ => (w - t) ^ n) ((n : ℂ) * (z - t) ^ (n - 1)) z := by
      have h4 := (hasDerivAt_pow n (z - (t : ℂ))).comp z ((hasDerivAt_id z).sub_const (t : ℂ))
      rw [mul_one] at h4
      exact h4
    exact (h3.mul hgz.differentiableAt.hasDerivAt).deriv
  have hdt : deriv (val c) (t : ℂ) = 0 := by
    rw [(hasDerivAt_val hc h0 h1).deriv, hd, zero_div, Complex.ofReal_zero]
  -- the order is at least two
  obtain ⟨ν, rfl⟩ : ∃ ν, n = ν + 2 := by
    refine ⟨n - 2, ?_⟩
    by_contra hcon
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with rfl | rfl
    · have h2 := hfg.self_of_nhds
      rw [val_ofReal, hv, pow_zero, one_mul, Complex.ofReal_zero] at h2
      exact hg0 h2.symm
    · have h2 := hder.self_of_nhds
      rw [hdt] at h2
      simp at h2
      exact hg0 h2.symm
  -- bounds for `g` and for the second factor of the derivative
  set G : ℝ := ‖g t‖ with hG
  have hGpos : 0 < G := norm_pos_iff.2 hg0
  have e1 : ∀ᶠ z in 𝓝 (t : ℂ), ‖g z‖ < 2 * G :=
    hg.continuousAt.norm.eventually (gt_mem_nhds (by show ‖g t‖ < 2 * G; linarith))
  have e2 : ∀ᶠ z in 𝓝 (t : ℂ), g z ≠ 0 := hg.continuousAt.eventually_ne hg0
  have e3 : ∀ᶠ z in 𝓝 (t : ℂ), G < ‖((ν : ℂ) + 2) * g z + (z - t) * deriv g z‖ := by
    have h2 : ContinuousAt (fun z : ℂ => ((ν : ℂ) + 2) * g z + (z - t) * deriv g z) (t : ℂ) :=
      (continuousAt_const.mul hg.continuousAt).add
        ((continuousAt_id.sub continuousAt_const).mul hg.deriv.continuousAt)
    refine h2.norm.eventually (lt_mem_nhds ?_)
    have h3 : ‖((ν : ℂ) + 2)‖ = (ν : ℝ) + 2 := by
      have : ((ν : ℂ) + 2) = (((ν : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [sub_self, zero_mul, add_zero, norm_mul, h3]
    rw [← hG]
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    nlinarith
  have hreal : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝 t) (𝓝 (t : ℂ)) := Complex.continuous_ofReal.tendsto t
  refine ⟨ν, (2 * G) ^ (ν + 1) / ((t / 2) ^ (ν + 2) * G ^ (ν + 2)), by positivity, ?_⟩
  filter_upwards [hreal.eventually hfg, hreal.eventually hder, hreal.eventually e1, hreal.eventually e2,
    hreal.eventually e3, Ioo_mem_nhds (by linarith : t / 2 < t) h1] with x h2 h3 h4 h5 h6 h7 hx
  have hx0 : 0 < x := by linarith [h7.1]
  have hxt : 0 < |x - t| := abs_pos.2 (sub_ne_zero.2 hx)
  have hnorm : ‖(x : ℂ) - t‖ = |x - t| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h8 : |rval c x| = |x - t| ^ (ν + 2) * ‖g x‖ := by
    rw [← Real.norm_eq_abs (rval c x), ← Complex.norm_real, ← val_ofReal, h2, norm_mul, norm_pow, hnorm]
  have h9 : |rder c x| = x * (|x - t| ^ (ν + 1) * ‖((ν : ℂ) + 2) * g x + (x - t) * deriv g x‖) := by
    have h10 := (hasDerivAt_val hc hx0 h7.2).deriv
    rw [h3] at h10
    have h11 : ((ν + 2 : ℕ) : ℂ) * ((x : ℂ) - t) ^ (ν + 2 - 1) * g x + ((x : ℂ) - t) ^ (ν + 2) * deriv g x =
        ((x : ℂ) - t) ^ (ν + 1) * (((ν : ℂ) + 2) * g x + (x - t) * deriv g x) := by
      rw [show ν + 2 - 1 = ν + 1 by omega]
      push_cast
      ring
    rw [h11] at h10
    have h12 := congrArg norm h10
    rw [norm_mul, norm_pow, hnorm, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hx0] at h12
    rw [h12, mul_div_cancel₀ _ hx0.ne']
  constructor
  · intro h10
    rw [h10, abs_zero] at h8
    exact (mul_pos (pow_pos hxt _) (norm_pos_iff.2 h5)).ne h8
  · have h10 : |rval c x| ^ (ν + 1) ≤ (|x - t| ^ (ν + 2) * (2 * G)) ^ (ν + 1) := by
      rw [h8]
      gcongr
    have h11 : (t / 2 * (|x - t| ^ (ν + 1) * G)) ^ (ν + 2) ≤ |rder c x| ^ (ν + 2) := by
      rw [h9]
      have := h7.1.le
      gcongr
    refine h10.trans ?_
    calc (|x - t| ^ (ν + 2) * (2 * G)) ^ (ν + 1)
        = (2 * G) ^ (ν + 1) / ((t / 2) ^ (ν + 2) * G ^ (ν + 2)) *
            (t / 2 * (|x - t| ^ (ν + 1) * G)) ^ (ν + 2) := by
          have h12 : (t / 2) ^ (ν + 2) * G ^ (ν + 2) ≠ 0 := by positivity
          have h13 : (|x - t| ^ (ν + 2)) ^ (ν + 1) = (|x - t| ^ (ν + 1)) ^ (ν + 2) := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
          rw [mul_pow, mul_pow (t / 2), mul_pow (|x - t| ^ (ν + 1)), h13]
          field_simp <;> ring
      _ ≤ _ := by gcongr

/-! ### Tails of one sign -/

/-- A series with digits in `[0, B]` whose first nonzero digit has degree `k`. -/
theorem tail_bounds {E : ℕ → ℤ} (hE : ∀ i, 0 ≤ E i ∧ E i ≤ B) {k : ℕ} (h : ∀ i < k, E i = 0)
    (hk : 1 ≤ E k) {x r : ℝ} (h0 : 0 < x) (hx : x ≤ r) (hr : r < 1) :
    x ^ k ≤ rval E x ∧ 0 ≤ rder E x ∧ rder E x ≤ ((k : ℝ) + 1) * (B / (1 - r) ^ 2) * x ^ k := by
  have h1 : x < 1 := by linarith
  have hb : Bdd B E := fun i => by rw [abs_of_nonneg (hE i).1]; exact (hE i).2
  have hb' : Bdd B fun i => E (i + k) := fun i => hb _
  have hpos : ∀ i, (0 : ℝ) ≤ (E (i + k) : ℝ) := fun i => by exact_mod_cast (hE _).1
  have hle : ∀ i, (E (i + k) : ℝ) ≤ B := fun i => by exact_mod_cast (hE _).2
  have hB : (0 : ℝ) ≤ B := (hpos 0).trans (hle 0)
  have hxk : 0 < x ^ k := by positivity
  have h2 : 1 ≤ rval (fun i => E (i + k)) x := by
    rw [rval_cons hb' h0 h1]
    have h3 : (1 : ℝ) ≤ (E (0 + k) : ℝ) := by rw [zero_add]; exact_mod_cast hk
    have h4 : 0 ≤ ∑' i : ℕ, (E (i + 1 + k) : ℝ) * x ^ (i + 1) :=
      tsum_nonneg fun i => mul_nonneg (hpos _) (by positivity)
    linarith
  have h3 : 0 ≤ rder (fun i => E (i + k)) x :=
    tsum_nonneg fun i => mul_nonneg (mul_nonneg (Nat.cast_nonneg i) (hpos _)) (by positivity)
  have h4 : rder (fun i => E (i + k)) x + k * rval (fun i => E (i + k)) x ≤
      ((k : ℝ) + 1) * (B / (1 - r) ^ 2) := by
    have h5 : HasSum (fun i : ℕ => ((i : ℝ) * (E (i + k) : ℝ) * x ^ i) + k * ((E (i + k) : ℝ) * x ^ i))
        (rder (fun i => E (i + k)) x + k * rval (fun i => E (i + k)) x) :=
      (summable_rder hb' h0 h1).hasSum.add ((summable_rval hb' h0 h1).hasSum.mul_left _)
    have h6 := (hasSum_succ_geom h0 h1).mul_left (((k : ℝ) + 1) * B)
    refine (hasSum_le (fun i => ?_) h5 h6).trans ?_
    · have h7 : ((i : ℝ) + k) * (E (i + k) : ℝ) ≤ ((k : ℝ) + 1) * B * ((i : ℝ) + 1) := by
        have h8 : (i : ℝ) + k ≤ ((k : ℝ) + 1) * ((i : ℝ) + 1) := by
          have : (0 : ℝ) ≤ (k : ℝ) * i := by positivity
          nlinarith
        calc ((i : ℝ) + k) * (E (i + k) : ℝ) ≤ (((k : ℝ) + 1) * ((i : ℝ) + 1)) * B :=
              mul_le_mul h8 (hle i) (hpos i) (by positivity)
          _ = _ := by ring
      calc (i : ℝ) * (E (i + k) : ℝ) * x ^ i + k * ((E (i + k) : ℝ) * x ^ i)
          = ((i : ℝ) + k) * (E (i + k) : ℝ) * x ^ i := by ring
        _ ≤ ((k : ℝ) + 1) * B * ((i : ℝ) + 1) * x ^ i := mul_le_mul_of_nonneg_right h7 (by positivity)
        _ = _ := by ring
    · have h7 : 1 / (1 - x) ^ 2 ≤ 1 / (1 - r) ^ 2 := by
        have : 0 < 1 - r := by linarith
        gcongr
      calc ((k : ℝ) + 1) * B * (1 / (1 - x) ^ 2) ≤ ((k : ℝ) + 1) * B * (1 / (1 - r) ^ 2) := by gcongr
        _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [rval_shift hb h h0 h1]
    nlinarith
  · rw [rder_shift hb h h0 h1]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : 0 ≤ (k : ℝ) * rval (fun i => E (i + k)) x := by positivity
    positivity
  · rw [rder_shift hb h h0 h1, mul_comm (x ^ k)]
    exact mul_le_mul_of_nonneg_right h4 hxk.le

theorem rval_smul_sub {c' : ℕ → ℤ} (hc : Bdd B c) (hc' : Bdd B c') (σ : ℤ) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 1) : rval (fun i => σ * (c i - c' i)) x = σ * (rval c x - rval c' x) := by
  unfold rval
  rw [← (summable_rval hc h0 h1).tsum_sub (summable_rval hc' h0 h1), ← tsum_mul_left]
  exact tsum_congr fun i => by push_cast; ring

theorem rder_smul_sub {c' : ℕ → ℤ} (hc : Bdd B c) (hc' : Bdd B c') (σ : ℤ) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 1) : rder (fun i => σ * (c i - c' i)) x = σ * (rder c x - rder c' x) := by
  unfold rder
  rw [← (summable_rder hc h0 h1).tsum_sub (summable_rder hc' h0 h1), ← tsum_mul_left]
  exact tsum_congr fun i => by push_cast; ring

/-! ### Inactive double zeros are isolated -/

/-- An inactive double zero is an isolated point of `𝒟_h`. -/
theorem inactive_isolated (hH : 1 ≤ H) (h0 : 0 < t) (h1 : t < 1) (hA : t ∉ Spec.A H) :
    ∀ᶠ x in 𝓝 t, x ∈ Spec.D H → x = t := by
  have hcore : (t : ℂ) ∉ ArithmeticTopology.coreClosure (H : ℤ) := fun h =>
    hA ⟨h0, h1, (ArithmeticTopology.coreClosure_inv_iff (H : ℤ) (t : ℂ)).2 h⟩
  have key : ∀ᶠ x : ℝ in 𝓝 t, ∀ c ∈ {c : ℕ → ℤ | Bdd H c}, c 0 = 1 → Q c (x : ℂ) → x = t := by
    refine (isCompact_bdd (H : ℤ)).eventually_forall_of_forall_eventually (x₀ := t)
      (P := fun x c => Bdd H c → c 0 = 1 → Q c (x : ℂ) → x = t) (fun c hc => ?_) |>.mono
      fun x hx c hc => hx c hc hc
    by_cases hcQ : c 0 = 1 ∧ Q c t
    swap
    · -- `c` is not a witness at `t`
      rcases not_and_or.1 hcQ with h | h
      · have h2 : ∀ᶠ p : ℝ × (ℕ → ℤ) in 𝓝 (t, c), p.2 0 ∈ ({c 0} : Set ℤ) :=
          (continuous_snd.tendsto (t, c)).eventually ((isOpen_coord 0 {c 0}).mem_nhds rfl)
        filter_upwards [h2] with p hp _ hp0 _
        rw [mem_singleton_iff, hp0] at hp
        exact absurd hp.symm h
      · have hn : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
        have h2 : Tendsto (fun p : ℝ × (ℕ → ℤ) => ((p.1 : ℂ), p.2)) (𝓝 (t, c)) (𝓝 ((t : ℂ), c)) :=
          ((Complex.continuous_ofReal.comp continuous_fst).prodMk continuous_snd).tendsto (t, c)
        filter_upwards [h2.eventually (eventually_not_Q hn hc h)] with p hp hpb _ hpQ
        exact absurd hpQ (hp hpb)
    obtain ⟨hc0, hQ⟩ := hcQ
    obtain ⟨hv, hd⟩ := (Q_ofReal h0.ne').1 hQ
    -- the constant tail of `c`
    obtain ⟨σ, hσ, N, hN⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ N, ∀ n, N ≤ n → σ * c n = H := by
      obtain ⟨hz, hder⟩ := (double_iff_Q hc hc0 h0 h1).2 hQ
      rw [series_eq_digits] at hz hder
      obtain ⟨σ, hσ, N, hN⟩ := inactive_tail (by exact_mod_cast hH)
        (fun n => by rw [abs_neg]; exact hc (n + 1)) h0 h1 hz hder hcore
      refine ⟨-σ, by omega, N + 1, fun n hn => ?_⟩
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have := hN j (by omega)
      rcases hσ with rfl | rfl <;> omega
    obtain ⟨ν, κ, hκ, hord⟩ := exists_order hc (by rw [hc0]; exact one_ne_zero) h0 h1 hv hd
    -- a large degree
    obtain ⟨r, hr1, hr2⟩ := exists_between h1
    have hr0 : 0 < r := by linarith
    set C : ℝ := (((2 * H : ℤ)) : ℝ) / (1 - r) ^ 2 with hC
    have hC0 : 0 ≤ C := by positivity
    obtain ⟨K, hKN, hK⟩ : ∃ K, N ≤ K ∧ ∀ k, K ≤ k → κ * ((((k : ℝ) + 1) * C) ^ (ν + 2) * r ^ k) < 1 := by
      have h2 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (ν + 2)
        (show |r| < 1 by rw [abs_of_pos hr0]; exact hr2)).comp (tendsto_add_atTop_nat 1)
      have h3 := h2.const_mul (κ * C ^ (ν + 2) / r)
      rw [mul_zero] at h3
      obtain ⟨K, hK⟩ := eventually_atTop.1 (h3.eventually (gt_mem_nhds one_pos))
      refine ⟨max N K, le_max_left _ _, fun k hk => ?_⟩
      refine lt_of_eq_of_lt ?_ (hK k ((le_max_right _ _).trans hk))
      simp only [Function.comp_apply]
      push_cast
      rw [mul_pow, pow_succ r k]
      field_simp <;> ring
    have h2 : ∀ᶠ p : ℝ × (ℕ → ℤ) in 𝓝 (t, c), ∀ i ∈ Finset.range K, p.2 i ∈ ({c i} : Set ℤ) := by
      rw [Finset.eventually_all]
      exact fun i _ => (continuous_snd.tendsto (t, c)).eventually ((isOpen_coord i {c i}).mem_nhds rfl)
    have h3 : Tendsto (fun p : ℝ × (ℕ → ℤ) => p.1) (𝓝 (t, c)) (𝓝 t) := continuous_fst.tendsto (t, c)
    filter_upwards [h2, h3.eventually hord, h3.eventually (Ioo_mem_nhds h0 hr1)] with p hp hpo hpI hpb hp0 hpQ
    obtain ⟨x, c'⟩ := p
    simp only at hp hpo hpI hpb hp0 hpQ ⊢
    by_contra hne
    obtain ⟨hx0, hxr⟩ := hpI
    have hx1 : x < 1 := by linarith
    obtain ⟨hv', hd'⟩ := (Q_ofReal hx0.ne').1 hpQ
    obtain ⟨hcx, hest⟩ := hpo hne
    -- the difference of the two series
    set E : ℕ → ℤ := fun i => σ * (c i - c' i) with hEdef
    have hagree : ∀ i < K, c' i = c i := fun i hi => hp i (Finset.mem_range.2 hi)
    have hE : ∀ i, 0 ≤ E i ∧ E i ≤ 2 * H := fun i => by
      rcases lt_or_ge i K with hi | hi
      · simp only [hEdef, hagree i hi, sub_self, mul_zero]
        constructor <;> positivity
      · have h4 := hN i (hKN.trans hi)
        have h5 := abs_le.1 (hpb i)
        simp only [hEdef, mul_sub, h4]
        rcases hσ with rfl | rfl <;> constructor <;> omega
    have hval : rval E x = σ * rval c x := by rw [rval_smul_sub hc hpb σ hx0 hx1, hv', sub_zero]
    have hder' : rder E x = σ * rder c x := by rw [rder_smul_sub hc hpb σ hx0 hx1, hd', sub_zero]
    have habs : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
    have hex : ∃ k, E k ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      have h4 : rval E x = 0 := by unfold rval; simp [hcon]
      rw [hval] at h4
      rcases mul_eq_zero.1 h4 with h | h
      · rw [h, abs_zero] at habs; exact zero_ne_one habs
      · exact hcx h
    classical
    set k := Nat.find hex with hk
    have hk1 : ∀ i < k, E i = 0 := fun i hi => not_not.1 (Nat.find_min hex hi)
    have hk2 : 1 ≤ E k := by
      have h4 : E k ≠ 0 := Nat.find_spec hex
      have := (hE k).1
      omega
    have hKk : K ≤ k := by
      by_contra hcon
      have h4 : E k = 0 := by simp only [hEdef, hagree k (by omega), sub_self, mul_zero]
      omega
    obtain ⟨b1, b2, b3⟩ := tail_bounds hE hk1 hk2 hx0 hxr.le hr2
    have hxk : 0 < x ^ k := by positivity
    have hv2 : rval E x = |rval c x| := by
      rw [← abs_of_pos (hxk.trans_le b1), hval, abs_mul, habs, one_mul]
    have hd2 : rder E x = |rder c x| := by
      rw [← abs_of_nonneg b2, hder', abs_mul, habs, one_mul]
    rw [hv2] at b1
    rw [hd2] at b3
    have hvpos : 0 < |rval c x| ^ (ν + 1) := pow_pos (abs_pos.2 hcx) _
    have h6 : |rder c x| ^ (ν + 2) ≤ (((k : ℝ) + 1) * C) ^ (ν + 2) * r ^ k * |rval c x| ^ (ν + 1) := by
      calc |rder c x| ^ (ν + 2) ≤ (((k : ℝ) + 1) * C * x ^ k) ^ (ν + 2) := by gcongr
        _ = (((k : ℝ) + 1) * C) ^ (ν + 2) * x ^ k * (x ^ k) ^ (ν + 1) := by
          rw [mul_pow, pow_succ' (x ^ k) (ν + 1), ← mul_assoc]
        _ ≤ (((k : ℝ) + 1) * C) ^ (ν + 2) * r ^ k * |rval c x| ^ (ν + 1) := by
          have := hxr.le
          gcongr
    have h7 := hK k hKk
    have h8 : κ * |rder c x| ^ (ν + 2) ≤
        κ * ((((k : ℝ) + 1) * C) ^ (ν + 2) * r ^ k) * |rval c x| ^ (ν + 1) := by
      rw [mul_assoc κ]
      exact mul_le_mul_of_nonneg_left h6 hκ.le
    have h9 : κ * ((((k : ℝ) + 1) * C) ^ (ν + 2) * r ^ k) * |rval c x| ^ (ν + 1) < 1 * |rval c x| ^ (ν + 1) :=
      mul_lt_mul_of_pos_right h7 hvpos
    linarith
  filter_upwards [key] with x hx hxD
  obtain ⟨-, -, c, hc, hc0, hQ⟩ := (mem_D_iff hH).1 hxD
  exact hx c hc hc0 hQ

end

end Pronic.Cascade

namespace Pronic

open Cascade

/-- **Lemma 2.6.** Active points are double zeros. Every double zero `t` satisfies `t⁻¹ ≤ 1 + √h`. In the case of
equality the series is `(1 - t⁻¹ z)² / (1 - z)`; its coefficients are `1`, `-(1 + 2√h)` and then `h` in every
degree. (The coefficient of `z^(k+1)` is `a k`.) -/
theorem lemma_2_6 {h : ℕ} (hh : 1 ≤ h) :
    Spec.A h ⊆ Spec.D h ∧ ∀ t ∈ Spec.D h, t⁻¹ ≤ 1 + Real.sqrt h ∧
      (t⁻¹ = 1 + Real.sqrt h → ∀ a, Spec.Admissible h a → Spec.series a t = 0 →
        HasDerivAt (Spec.series a) 0 (t : ℂ) →
        (a 0 : ℝ) = -(1 + 2 * Real.sqrt h) ∧ (∀ k, 1 ≤ k → a k = h) ∧
          ∀ z : ℂ, ‖z‖ < 1 → Spec.series a z = (1 - (t : ℂ)⁻¹ * z) ^ 2 / (1 - z)) := by
  refine ⟨A_subset_D hh, fun t ht => ?_⟩
  obtain ⟨h0, h1, c, hc, hc0, hQ⟩ := (mem_D_iff hh).1 ht
  have hs0 := Real.sqrt_nonneg (h : ℝ)
  have hs2 : Real.sqrt (h : ℝ) ^ 2 = h := Real.sq_sqrt (Nat.cast_nonneg h)
  have hinv : 1 < t⁻¹ := one_lt_inv_iff₀.2 ⟨h0, h1⟩
  constructor
  · obtain ⟨hv, hd⟩ := (Q_ofReal h0.ne').1 hQ
    have h2 := (inv_le_of_double hc hc0 h0 h1 hv hd).1
    have h3 := Real.le_sqrt_of_sq_le h2
    linarith
  · intro heq a ha hz hder
    have hb := bdd_cons1 hh ha
    have hQ' := (double_iff_Q hb rfl h0 h1).1 ⟨hz, hder⟩
    obtain ⟨hv, hd⟩ := (Q_ofReal h0.ne').1 hQ'
    have htail := (inv_le_of_double hb rfl h0 h1 hv hd).2 (by rw [heq]; linarith [hs2])
    have hk : ∀ k, 1 ≤ k → a k = h := fun k hk => by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact htail j
    have hn : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
    -- the first coefficient, from the value at `t`
    have ha0 : (a 0 : ℝ) = -(1 + 2 * Real.sqrt h) := by
      have h2 := val_of_tail hb rfl htail hn
      rw [hQ'.1] at h2
      have h3 : (0 : ℝ) = 1 + (a 0 : ℝ) * t + (h : ℝ) * t ^ 2 / (1 - t) := by exact_mod_cast h2
      have h4 : t * (1 + Real.sqrt h) = 1 := by rw [← heq]; exact mul_inv_cancel₀ h0.ne'
      have h5 : 1 - t = t * Real.sqrt h := by linarith
      have hs : Real.sqrt (h : ℝ) ≠ 0 := by
        have : (0 : ℝ) < h := by exact_mod_cast hh
        exact (Real.sqrt_pos.2 this).ne'
      have h6 : (h : ℝ) * t ^ 2 / (1 - t) = Real.sqrt h * t := by
        rw [h5, div_eq_iff (mul_ne_zero h0.ne' hs)]
        linear_combination (-(t ^ 2)) * hs2
      rw [h6] at h3
      have h7 : ((a 0 : ℝ) + (1 + 2 * Real.sqrt h)) * t = 0 := by linarith
      have := (mul_eq_zero.1 h7).resolve_right h0.ne'
      linarith
    refine ⟨ha0, hk, fun z hz' => ?_⟩
    have h2 : Spec.series a z = val (cons1 a) z := series_eq hb rfl hz'
    have h3 := val_of_tail hb rfl htail hz'
    have h4 : (cons1 a 1 : ℂ) = -(1 + 2 * (Real.sqrt h : ℂ)) := by
      have h5 : ((a 0 : ℝ) : ℂ) = ((-(1 + 2 * Real.sqrt h) : ℝ) : ℂ) := by rw [ha0]
      push_cast at h5
      exact h5
    have h5 : ((t : ℂ))⁻¹ = 1 + (Real.sqrt h : ℂ) := by rw [← Complex.ofReal_inv, heq]; push_cast; ring
    have h6 : (h : ℂ) = (Real.sqrt h : ℂ) ^ 2 := by rw [← Complex.ofReal_pow, hs2]; simp
    have h7 : (1 : ℂ) - z ≠ 0 := by
      intro h8
      have : z = 1 := by linear_combination -h8
      rw [this, norm_one] at hz'
      exact lt_irrefl _ hz'
    rw [h2, h3, h4, h5, h6]
    field_simp
    ring

/-- **Lemma 2.7.** An inactive double zero is an isolated point of `𝒟_h`; `𝒟_h ⊆ 𝒜_{h+1}`; at most countably
many double zeros are inactive; an interval of double zeros is active, with its endpoints in `(0,1)`. -/
theorem lemma_2_7 {h : ℕ} (hh : 1 ≤ h) :
    (∀ t ∈ Spec.D h \ Spec.A h, ∃ δ > 0, ∀ x ∈ Spec.D h, |x - t| < δ → x = t) ∧
      Spec.D h ⊆ Spec.A (h + 1) ∧ (Spec.D h \ Spec.A h).Countable ∧
      ∀ a b : ℝ, a < b → Ioo a b ⊆ Spec.D h → Icc a b ∩ Ioo 0 1 ⊆ Spec.A h := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_, fun a b hab hI => ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (inactive_isolated hh ht.1.1 ht.1.2.1 ht.2)
    exact ⟨δ, hδ, fun x hx hxt => hball (by rwa [Real.dist_eq]) hx⟩
  · obtain ⟨h0, h1, c, hc, hc0, hQ⟩ := (mem_D_iff hh).1 ht
    have hlt : ∀ j, c j < ((h + 1 : ℕ) : ℤ) ∧ -((h + 1 : ℕ) : ℤ) < c j := fun j => by
      have := abs_le.1 (hc j)
      push_cast
      constructor <;> omega
    exact Flexible.mem_A (by omega) h0 h1 ⟨c, fun j => (hc j).trans (by push_cast; omega), hc0, hQ,
      fun n => ⟨n, le_rfl, (hlt n).1⟩, fun n => ⟨n, le_rfl, (hlt n).2⟩⟩
  · rw [D_eq]
    exact ArithmeticTopology.DoubleZeroPersistence.inactive_double_zeros_countable hh
  · rw [D_eq] at hI
    exact ArithmeticTopology.DoubleZeroPersistence.double_zero_interval_subset_active hh hab hI

end Pronic
