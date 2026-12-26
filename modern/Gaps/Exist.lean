import Gaps.Local

/-!
# Double zeros with prescribed first digits

`exists_double`: if the largest completion of a block is positive on an interval, and the smallest one is
negative at its centre and positive at its ends, then some completion is nonnegative on the interval and
has a double zero inside. It is the lexicographically smallest nonnegative completion.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

/-- The digits after `k` are replaced by `-H`. -/
def low (H : ℕ) (c : ℕ → ℤ) (k : ℕ) : ℕ → ℤ := fun i => if i ≤ k then c i else -(H : ℤ)

theorem low_of_le {c : ℕ → ℤ} {k i : ℕ} (h : i ≤ k) : low H c k i = c i := by simp [low, h]

theorem low_of_lt {c : ℕ → ℤ} {k i : ℕ} (h : k < i) : low H c k i = -(H : ℤ) := by
  simp [low, Nat.not_le.2 h]

theorem bdd_low {c : ℕ → ℤ} (hc : Bdd H c) (k : ℕ) : Bdd H (low H c k) := fun i => by
  by_cases h : i ≤ k
  · rw [low_of_le h]; exact hc i
  · rw [low_of_lt (by omega), abs_neg, abs_of_nonneg (Int.natCast_nonneg H)]

/-- Comparison of two series, coefficient by coefficient. -/
theorem rval_mono {B : ℤ} {f g : ℕ → ℤ} (hf : Bdd B f) (hg : Bdd B g) (h : ∀ i, f i ≤ g i) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1) : rval f s ≤ rval g s :=
  hasSum_le (fun i => mul_le_mul_of_nonneg_right (by exact_mod_cast h i) (pow_nonneg h0.le i))
    (summable_rval hf h0 h1).hasSum (summable_rval hg h0 h1).hasSum

theorem exists_double (hH : 1 ≤ H) {c : ℕ → ℤ} (hc : Bdd H c) (k : ℕ) (hcH : ∀ i, k < i → c i = H)
    {t ε : ℝ} (hε : 0 < ε) (hI : ∀ s : ℝ, |s - t| ≤ ε → 0 < s ∧ s < 1)
    (h2 : ∀ s : ℝ, |s - t| ≤ ε → 1 ≤ 2 * (H : ℝ) * (s / (1 - s)))
    (hpos : ∀ s : ℝ, |s - t| ≤ ε → 0 < rval c s) (hneg : rval (low H c k) t < 0)
    (hend : ∀ s : ℝ, |s - t| = ε → 0 < rval (low H c k) s) :
    ∃ f x, Bdd H f ∧ (∀ i ≤ k, f i = c i) ∧ |x - t| < ε ∧ rval f x = 0 ∧ rder f x = 0 := by
  have hH0 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have hr0 : (0 : ℝ) < 1 / (4 * (H : ℝ) + 4) := by positivity
  have hr1 : 1 / (4 * (H : ℝ) + 4) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) H]
  -- the lexicographically smallest completion
  obtain ⟨f, ⟨hfB, hfc, -, hf0⟩, hmin⟩ := (isCompact_completions (H := H) c k hI).exists_isMinOn
    ⟨c, hc, fun _ _ => rfl, fun _ _ h => h, fun s hs => (hpos s hs).le⟩
    ((continuousOn_rval H hr0 hr1).mono fun f hf => hf.1)
  have hmin' : ∀ g : ℕ → ℤ, Bdd H g → (∀ i ≤ k, g i = c i) →
      ∀ j, (∀ i < j, g i = f i) → g j = f j - 1 → ∃ s : ℝ, |s - t| ≤ ε ∧ rval g s < 0 := by
    intro g hg hgc j hj1 hj2
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact absurd (hmin (show g ∈ Completions H c k t ε from
      ⟨hg, hgc, fun i hi h => absurd (hcH i hi) h.ne, hcon⟩))
      (not_le.2 (rval_lt_of_lower hfB hg hj1 hj2))
  have hflow : ∀ s : ℝ, |s - t| ≤ ε → rval (low H c k) s ≤ rval f s := fun s hs =>
    rval_mono (bdd_low hc k) hfB (fun i => by
      by_cases h : i ≤ k
      · rw [low_of_le h, hfc i h]
      · rw [low_of_lt (by omega)]; exact (abs_le.1 (hfB i)).1) (hI s hs).1 (hI s hs).2
  -- infinitely many of its digits are larger than `-H`
  have hfree : ∀ n, ∃ j, n ≤ j ∧ -(H : ℤ) < f j := by
    by_contra hcon
    simp only [not_forall, not_exists, not_and, not_lt] at hcon
    obtain ⟨n, hn⟩ := hcon
    by_cases hex : ∃ j, k < j ∧ -(H : ℤ) < f j
    · -- lower the last one by one, and raise all later digits to `H`
      obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := Set.exists_max_image {j | k < j ∧ -(H : ℤ) < f j} id
        ((Set.finite_lt_nat n).subset fun j hj => by
          by_contra h
          exact absurd (hn j (not_lt.1 h)) (not_le.2 hj.2)) hex
      have hj4 : ∀ i, j < i → f i = -(H : ℤ) := fun i hi => by
        refine le_antisymm ?_ (abs_le.1 (hfB i)).1
        by_contra h
        exact absurd (hj3 i ⟨hj1.trans hi, not_le.1 h⟩) (not_le.2 hi)
      set g : ℕ → ℤ := fun i => if i < j then f i else if i = j then f j - 1 else H with hg
      have g1 : ∀ i < j, g i = f i := fun i hi => by simp [hg, hi]
      have g2 : g j = f j - 1 := by simp [hg]
      have g3 : ∀ i, j < i → g i = H := fun i hi => by simp [hg, not_lt.2 hi.le, hi.ne']
      have hgB : Bdd H g := fun i => by
        rcases lt_trichotomy i j with h | h | h
        · rw [g1 i h]; exact hfB i
        · rw [h, g2, abs_le]
          have := (abs_le.1 (hfB j)).2
          constructor <;> omega
        · rw [g3 i h, abs_le]; constructor <;> omega
      obtain ⟨s, hs, hs'⟩ := hmin' g hgB (fun i hi => by rw [g1 i (by omega), hfc i hi]) j g1 g2
      obtain ⟨h0, h1⟩ := hI s hs
      have h2' := rval_sub_shift hgB hfB g1 h0 h1
      have h3 := le_rval (hgB.sub_shift hfB j) (l := 2 * H) (fun i => by
        rw [g3 _ (by omega), hj4 _ (by omega)]
        push_cast
        linarith) h0 h1
      have h4 : ((g (0 + j) - f (0 + j) : ℤ) : ℝ) = -1 := by rw [zero_add, g2]; push_cast; ring
      have h5 := h2 s hs
      rw [h4] at h3
      have h7 : 0 ≤ s ^ j * rval (fun i => g (i + j) - f (i + j)) s :=
        mul_nonneg (by positivity) (by linarith)
      linarith [hf0 s hs]
    · -- otherwise it is negative at `t`
      simp only [not_exists, not_and, not_lt] at hex
      have hf4 : f = low H c k := by
        funext i
        by_cases h : i ≤ k
        · rw [low_of_le h, hfc i h]
        · rw [low_of_lt (by omega)]
          exact le_antisymm (hex i (by omega)) (abs_le.1 (hfB i)).1
      have h7 := hf0 t (by simpa using hε.le)
      rw [hf4] at h7
      linarith
  -- it has a zero in the interval
  obtain ⟨x, hx, hx0⟩ : ∃ x : ℝ, |x - t| ≤ ε ∧ rval f x = 0 := by
    by_contra hcon
    simp only [not_exists, not_and] at hcon
    have hmem : ∀ s ∈ Metric.closedBall t ε, |s - t| ≤ ε := fun s hs => by
      rwa [Metric.mem_closedBall, Real.dist_eq] at hs
    obtain ⟨n, hn⟩ := exists_cylinder (eventually_rval_pos hfB (isCompact_closedBall t ε)
      (fun s hs => hI s (hmem s hs))
      (fun s hs => lt_of_le_of_ne (hf0 s (hmem s hs)) (Ne.symm (hcon s (hmem s hs)))))
    obtain ⟨j, hj, hj'⟩ := hfree (max n (k + 1))
    have hj1 : n ≤ j := (le_max_left _ _).trans hj
    have hj2 : k + 1 ≤ j := (le_max_right _ _).trans hj
    have hgB : Bdd H (Function.update f j (f j - 1)) := fun i => by
      by_cases h : i = j
      · rw [h, Function.update_self, abs_le]
        have := (abs_le.1 (hfB j)).2
        constructor <;> omega
      · rw [Function.update_of_ne h]; exact hfB i
    have hg1 : ∀ i < j, Function.update f j (f j - 1) i = f i := fun i hi =>
      Function.update_of_ne hi.ne _ _
    obtain ⟨s, hs, hs'⟩ := hmin' _ hgB (fun i hi => by rw [hg1 i (by omega), hfc i hi]) j hg1
      (Function.update_self _ _ _)
    exact absurd (hn _ (fun i hi => hg1 i (by omega)) hgB s
      (by rwa [Metric.mem_closedBall, Real.dist_eq])) (not_lt.2 hs'.le)
  -- the zero is not an endpoint
  have hx' : |x - t| < ε := by
    refine lt_of_le_of_ne hx fun h => ?_
    linarith [hend x h, hflow x hx]
  obtain ⟨h0, h1⟩ := hI x hx
  refine ⟨f, x, hfB, hfc, hx', hx0, rder_eq_zero hfB h0 h1 hx0 ?_⟩
  have : Metric.ball t ε ∈ 𝓝 x := Metric.isOpen_ball.mem_nhds (by
    rwa [Metric.mem_ball, Real.dist_eq])
  filter_upwards [this] with s hs
  rw [Metric.mem_ball, Real.dist_eq] at hs
  exact hf0 s hs.le

end

end Pronic.Gaps
