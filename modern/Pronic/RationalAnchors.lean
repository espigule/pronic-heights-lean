import Pronic.Components

/-!
# Infinitely many components at the rational anchors

For `p ≥ 3` and `(p-1)² < h ≤ p² - 3`, `h ≠ p(p-1)`, the series
`(1 - pz)²/(1 - z) = 1 - (2p-1) z + (p-1)² (z² + z³ + ⋯)` is a live reference at height `h`, with
double zero `1/p`: descending if `h > p(p-1)` (Corollary 4.5 of the paper), ascending if `h < p(p-1)`
(Theorem 4.6). This is the main step of Theorem B (`rational_anchor`).
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Filter Topology Set

namespace Pronic.Cascade

noncomputable section

/-- The coefficients of `(1 - pz)²/(1 - z)`. -/
def central (p : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => -(2 * p - 1)
  | _ + 2 => (p - 1) ^ 2

theorem tsum_succ_pow {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : ∑' i : ℕ, t ^ (i + 1) = t / (1 - t) := by
  have := (hasSum_geometric_of_lt_one h0.le h1).mul_left t
  rw [← div_eq_mul_inv] at this
  rw [← this.tsum_eq]
  exact tsum_congr fun i => by ring

theorem central_bdd {p : ℤ} {h : ℤ} (hp : 3 ≤ p) (h1 : (p - 1) ^ 2 + 1 ≤ h) : Bdd h (central p) := by
  intro n
  match n with
  | 0 => simp only [central]; rw [abs_one]; nlinarith
  | 1 => simp only [central]; rw [abs_neg, abs_of_nonneg (by linarith)]; nlinarith
  | n + 2 => simp only [central]; rw [abs_of_nonneg (by positivity)]; linarith

theorem central_zero {p : ℤ} (hp : 3 ≤ p) :
    rval (central p) (1 / (p : ℝ)) = 0 ∧ rder (central p) (1 / (p : ℝ)) = 0 := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < 1 / (p : ℝ) := by positivity
  have h1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hb := central_bdd hp le_rfl
  set t := 1 / (p : ℝ) with ht
  have hpt : (p : ℝ) * t = 1 := by rw [ht]; field_simp
  have h1t : 1 - t ≠ 0 := by linarith
  have g0 := hasSum_geometric_of_lt_one h0.le h1
  have g1 := hasSum_succ_geom h0 h1
  constructor
  · unfold rval
    rw [← (summable_rval hb h0 h1).sum_add_tsum_nat_add 2]
    have e : ∑' i : ℕ, ((central p (i + 2) : ℤ) : ℝ) * t ^ (i + 2) = ((p : ℝ) - 1) ^ 2 * t ^ 2 * (1 - t)⁻¹ := by
      rw [← (g0.mul_left (((p : ℝ) - 1) ^ 2 * t ^ 2)).tsum_eq]
      refine tsum_congr fun i => ?_
      simp only [central]
      push_cast
      ring
    rw [e]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, central]
    push_cast
    field_simp
    linear_combination ((p : ℝ) * t - 1) * hpt
  · unfold rder
    rw [← (summable_rder hb h0 h1).sum_add_tsum_nat_add 2]
    have e : ∑' i : ℕ, ((i + 2 : ℕ) : ℝ) * ((central p (i + 2) : ℤ) : ℝ) * t ^ (i + 2) =
        ((p : ℝ) - 1) ^ 2 * t ^ 2 * (1 / (1 - t) ^ 2 + (1 - t)⁻¹) := by
      rw [← ((g1.add g0).mul_left (((p : ℝ) - 1) ^ 2 * t ^ 2)).tsum_eq]
      refine tsum_congr fun i => ?_
      simp only [central]
      push_cast
      ring
    rw [e]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, central]
    push_cast
    field_simp
    have hpp : (p : ℝ) = 1 / t := by rw [ht]; field_simp
    rw [hpp]
    field_simp
    ring

/-- The three comparison inequalities at `1/p`. -/
theorem central_ref {p h m : ℤ} (hp : 3 ≤ p) (hm : 1 ≤ m) (hm1 : m ≤ (p - 1) ^ 2)
    (h1 : (p - 1) ^ 2 + 1 ≤ h) (hl : h - m ≤ 2 * p - 3)
    (hI : 2 * h < 3 * (p - 1) ^ 2) : Ref h m (central p) (1 / (p : ℝ)) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : 0 < 1 / (p : ℝ) := by positivity
  have h1' : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hb := central_bdd hp h1
  obtain ⟨z0, z1⟩ := central_zero hp
  have hl' : ((h - m : ℤ) : ℝ) ≤ 2 * p - 3 := by exact_mod_cast hl
  have hI' : 2 * (h : ℝ) < 3 * ((p : ℝ) - 1) ^ 2 := by exact_mod_cast hI
  have e1 : (1 : ℝ) - 1 / p = (p - 1) / p := by field_simp
  have hpos : (0 : ℝ) < p - 1 := by linarith
  refine ⟨hm, by linarith, rfl, hb 1, fun j hj => ?_, h0, h1', z0, z1, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
    simp only [central]
    exact ⟨hm1, by linarith⟩
  · rw [e1]
    have : ((h - m : ℤ) : ℝ) * (1 / p) / ((p - 1) / p) = ((h - m : ℤ) : ℝ) / (p - 1) := by field_simp
    rw [this, div_lt_iff₀ hpos]
    linarith
  · rw [e1]
    have : ((h - m : ℤ) : ℝ) * (1 / p) ^ 2 / ((p - 1) / p) ^ 2 = ((h - m : ℤ) : ℝ) / (p - 1) ^ 2 := by
      field_simp
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [e1]
    have : 2 - ((h - m : ℤ) : ℝ) * (1 / p) - ((2 * h : ℤ) : ℝ) * (1 / p) ^ 3 / ((p - 1) / p) ^ 2 =
        (2 * p - ((h - m : ℤ) : ℝ) - 2 * h / (p - 1) ^ 2) / p := by
      push_cast
      field_simp <;> ring
    rw [this]
    refine div_pos ?_ (by linarith)
    have h3 : 2 * (h : ℝ) / (p - 1) ^ 2 < 3 := by
      rw [div_lt_iff₀ (by positivity)]
      exact hI'
    linarith

set_option maxHeartbeats 1000000 in
/-- For `p ≥ 3` and `(p-1)² < h ≤ p² - 3`, `h ≠ p(p-1)`, the core `𝒞_h` has arbitrarily small clopen
parts next to `1/p`; below the pronic height they contain `1/p`. -/
theorem rational_anchor {p h : ℕ} (hp : 3 ≤ p) (h1 : (p - 1) ^ 2 + 1 ≤ h) (h2 : h ≤ p ^ 2 - 3)
    (h3 : h ≠ p * (p - 1)) :
    LiveAt h (1 / (p : ℝ)) ∧
      (h < p * (p - 1) → SmallPartsAt h ((1 / (p : ℝ) : ℝ) : ℂ)) := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  have hr : 2 ≤ r := by omega
  rw [Nat.add_sub_cancel] at h1 h3
  have h2' : h + 3 ≤ (r + 1) ^ 2 := by
    have : 9 ≤ (r + 1) ^ 2 := by nlinarith
    omega
  have h1z : ((r : ℤ)) ^ 2 + 1 ≤ h := by exact_mod_cast h1
  have h2z : (h : ℤ) + 3 ≤ ((r : ℤ) + 1) ^ 2 := by exact_mod_cast h2'
  have hrz : (2 : ℤ) ≤ r := by exact_mod_cast hr
  have hpz : (3 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by push_cast; linarith
  have ecast : ((r + 1 : ℕ) : ℝ) = (((r + 1 : ℕ) : ℤ) : ℝ) := by push_cast; ring
  have hrr : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have ht0 : 0 < 1 / ((r + 1 : ℕ) : ℝ) := by positivity
  have ht1 : 1 / ((r + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; push_cast; linarith
  have hgeo : ∀ x : ℝ, ∑' i : ℕ, x * (1 / ((r + 1 : ℕ) : ℝ)) ^ (i + 1) = x / r := fun x => by
    have hr0 : (r : ℝ) ≠ 0 := by linarith
    have hr1 : (r : ℝ) + 1 ≠ 0 := by linarith
    have e : (1 : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) = r / (r + 1) := by
      push_cast; field_simp <;> ring
    rw [tsum_mul_left, tsum_succ_pow ht0 ht1, e]
    push_cast
    field_simp
  have hdig : ∀ N i : ℕ, 2 ≤ N → central ((r + 1 : ℕ) : ℤ) (N + 1 + i) = (r : ℤ) ^ 2 := fun N i hN => by
    obtain ⟨k, hk⟩ : ∃ k, N + 1 + i = k + 2 := ⟨N + i - 1, by omega⟩
    rw [hk]
    simp only [central]
    push_cast
    ring
  have hdigN : ∀ N : ℕ, 2 ≤ N → central ((r + 1 : ℕ) : ℤ) N = (r : ℤ) ^ 2 := fun N hN => by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    simp only [central]
    push_cast
    ring
  rcases lt_or_gt_of_ne h3 with h4 | h4
  · -- below the pronic height: ascending levels, `m = (p-1)(p-2)`
    have h4z : (h : ℤ) < ((r : ℤ) + 1) * r := by exact_mod_cast h4
    have R : Ref h ((r : ℤ) * (r - 1)) (central ((r + 1 : ℕ) : ℤ)) (1 / ((r + 1 : ℕ) : ℝ)) := by
      rw [ecast]
      refine central_ref hpz (by nlinarith) ?_ ?_ ?_ ?_ <;> push_cast <;> nlinarith
    have hA : Asc h ((r : ℤ) * (r - 1)) (central ((r + 1 : ℕ) : ℤ)) (1 / ((r + 1 : ℕ) : ℝ)) := by
      refine fun n => ⟨max n 2, le_max_left _ _, ?_, ?_⟩
      · rw [hdigN _ (le_max_right _ _)]; linarith
      · have e : ∀ i : ℕ, ((central ((r + 1 : ℕ) : ℤ) (max n 2 + 1 + i) : ℝ) -
            (((r : ℤ) * (r - 1) : ℤ) : ℝ)) * (1 / ((r + 1 : ℕ) : ℝ)) ^ (i + 1) =
            (r : ℝ) * (1 / ((r + 1 : ℕ) : ℝ)) ^ (i + 1) := fun i => by
          rw [hdig _ _ (le_max_right _ _)]
          push_cast
          ring
        simp only [e]
        rw [hgeo, div_self (by positivity)]
    have hS : SmallPartsAt h ((1 / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) := fun ε hε => R.small_clopen_asc hA hε
    exact ⟨⟨_, _, R, Or.inr hA⟩, fun _ => hS⟩
  · -- above the pronic height: descending levels, `m = (p-1)² - 1`
    have h4z : ((r : ℤ) + 1) * r < h := by exact_mod_cast h4
    have hr3 : (3 : ℤ) ≤ r := by nlinarith
    have R : Ref h ((r : ℤ) ^ 2 - 1) (central ((r + 1 : ℕ) : ℤ)) (1 / ((r + 1 : ℕ) : ℝ)) := by
      rw [ecast]
      refine central_ref hpz (by nlinarith) ?_ ?_ ?_ ?_ <;> push_cast <;> nlinarith
    refine ⟨⟨_, _, R, Or.inl ⟨1 / r, by positivity, fun n => ⟨max n 2, le_max_left _ _, ?_, ?_⟩⟩⟩,
      fun h5 => by rw [Nat.add_sub_cancel] at h5; omega⟩
    · rw [hdigN _ (le_max_right _ _)]; linarith
    · have e : ∀ i : ℕ, (((h : ℤ) : ℝ) - (central ((r + 1 : ℕ) : ℤ) (max n 2 + 1 + i) : ℝ)) *
          (1 / ((r + 1 : ℕ) : ℝ)) ^ (i + 1) = ((h : ℝ) - r ^ 2) * (1 / ((r + 1 : ℕ) : ℝ)) ^ (i + 1) := fun i => by
        rw [hdig _ _ (le_max_right _ _)]
        push_cast
        ring
      simp only [e]
      rw [hgeo, le_div_iff₀ (by positivity)]
      have h5 : ((r : ℝ) + 1) * r + 1 ≤ h := by exact_mod_cast h4z
      have : (1 + 1 / (r : ℝ)) * r = r + 1 := by field_simp
      rw [this]
      nlinarith

end

end Pronic.Cascade
