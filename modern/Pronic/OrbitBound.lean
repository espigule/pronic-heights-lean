import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The arithmetic core of the pronic double-zero bound

Lemma 3.1 of the paper: a real double zero `t` of a series `1 - ∑ dₖ zᵏ` with integer
coefficients `|dₖ| ≤ q(q-1)` satisfies `|t| ≥ 1/q`. Its proof runs a value–derivative
recursion at `x = 1/t`. This file proves the recursion step: if `x > q`, no orbit of the
recursion with such integer digits stays within the bounds that a double zero imposes.
-/

namespace Pronic

set_option maxHeartbeats 2000000 in
theorem no_bounded_orbit (q : ℕ) (hq : 2 ≤ q) (x : ℝ) (hx : (q : ℝ) < x)
    (d : ℕ → ℤ) (hd : ∀ n, |(d n : ℝ)| ≤ (q : ℝ) * (q - 1))
    (P V : ℕ → ℝ) (hP0 : P 0 = 1) (hV0 : V 0 = 1)
    (hPs : ∀ n, P (n + 1) = x * P n - d (n + 1))
    (hVs : ∀ n, V (n + 1) = x * V n + P (n + 1))
    (hPb : ∀ n, |P n| ≤ (q : ℝ) * (q - 1) / (x - 1))
    (hVb : ∀ n, |V n| ≤ (q : ℝ) * (q - 1) / (x - 1) ^ 2) : False := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set H : ℝ := (q : ℝ) * (q - 1) with hH
  set R : ℝ := x - 1 with hR
  set δ : ℝ := x - q with hδ
  have hR0 : 0 < R := by rw [hR]; linarith
  have hRq : (q : ℝ) - 1 < R := by rw [hR]; linarith
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- bounds without division
  have hPb' : ∀ n, -H ≤ R * P n ∧ R * P n ≤ H := by
    intro n
    have h1 := (le_div_iff₀ hR0).mp (hPb n)
    exact abs_le.mp (by rw [abs_mul, abs_of_pos hR0]; linarith)
  have hR2 : 0 < R ^ 2 := by positivity
  have hVb' : ∀ n, -H ≤ R ^ 2 * V n ∧ R ^ 2 * V n ≤ H := by
    intro n
    have h1 := (le_div_iff₀ hR2).mp (hVb n)
    exact abs_le.mp (by rw [abs_mul, abs_of_pos hR2]; linarith)
  -- δ < 1
  have hRsq : R ^ 2 ≤ H := by have := (hVb' 0).2; rw [hV0] at this; linarith
  have hδ1 : δ < 1 := by
    have : R < q := by nlinarith
    rw [hδ]; rw [hR] at this; linarith
  -- the first digit is 2q - 1
  have hV1 : V 1 = 2 * x - d 1 := by rw [hVs 0, hPs 0, hP0, hV0]; ring
  have hHlt : H < 2 * R ^ 2 := by rw [hH]; nlinarith
  have hd1lo : (2 * (q : ℝ) - 2) < d 1 := by
    have h := (hVb' 1).2
    rw [hV1] at h
    nlinarith
  have hd1hi : (d 1 : ℝ) < 2 * q := by
    have h := (hPb' 1).1
    rw [hPs 0, hP0] at h
    have key : 2 * q * R - (R * x + H) = δ * (1 - δ) := by rw [hR, hδ, hH]; ring
    nlinarith [mul_pos hδ0 (sub_pos.mpr hδ1)]
  have hd1 : d 1 = 2 * (q : ℤ) - 1 := by
    have a : (2 * (q : ℤ) - 2) < d 1 := by exact_mod_cast hd1lo
    have b : d 1 < 2 * (q : ℤ) := by exact_mod_cast hd1hi
    omega
  have hd1r : (d 1 : ℝ) = 2 * q - 1 := by rw [hd1]; push_cast; ring
  -- q = 2 is impossible
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · have hq2' : q = 2 := by omega
    have := hd 1
    rw [hd1r, abs_le] at this
    subst hq2'
    norm_num at this
  have hq3' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
  -- the forcing cone
  set A : ℝ := ((q : ℝ) - 1) ^ 2 with hA
  let U : ℕ → ℝ := fun n => R * P (n + 1) + A
  let W : ℕ → ℝ := fun n => R ^ 2 * V (n + 1) - A
  have hUlo : ∀ n, -((q : ℝ) - 1) ≤ U n := by
    intro n; have := (hPb' (n + 1)).1; simp only [U]; rw [hA]; rw [hH] at this; nlinarith
  have hUhi : ∀ n, U n ≤ H + A := by intro n; have := (hPb' (n + 1)).2; simp only [U]; linarith
  have hWhi : ∀ n, W n ≤ (q : ℝ) - 1 := by
    intro n; have := (hVb' (n + 1)).2; simp only [W]; rw [hA]; rw [hH] at this; nlinarith
  have hxR : x = R + 1 := by rw [hR]; ring
  have hU0 : U 0 = δ ^ 2 := by
    simp only [U]; rw [hPs 0, hP0, hd1r, hA, hR, hδ]; ring
  have hW0 : W 0 = δ * (2 * R ^ 2 + x + q - 2) := by
    simp only [W]; rw [hV1, hd1r, hA, hR, hδ]; ring
  have step : ∀ n, U n = x ^ n * δ ^ 2 ∧ 0 ≤ U n ∧ x * ((q : ℝ) - 1) * U n < δ * W n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by rw [hU0]; ring, by rw [hU0]; positivity, ?_⟩
      rw [hU0, hW0]
      have hk : δ * (δ * (2 * R ^ 2 + x + q - 2)) - x * ((q : ℝ) - 1) * δ ^ 2
          = δ ^ 2 * R * (2 * x - q) := by rw [hxR]; ring
      have : 0 < δ ^ 2 * R * (2 * x - q) := by
        apply mul_pos (mul_pos (by positivity) hR0); linarith
      linarith
    | succ n ih =>
      obtain ⟨hUn, hUn0, hcone⟩ := ih
      -- the next digit
      set j : ℤ := d (n + 2) + ((q : ℤ) - 1) ^ 2 with hj
      have hjr : (d (n + 2) : ℝ) = j - A := by rw [hj, hA]; push_cast; ring
      have hU' : U (n + 1) = x * U n - R * j := by
        simp only [U]
        rw [show n + 1 + 1 = n + 2 by ring, hPs (n + 1), hjr, hxR]; ring
      have hW' : W (n + 1) = x * W n + R * U (n + 1) := by
        simp only [W, U]
        rw [show n + 1 + 1 = n + 2 by ring, hVs (n + 1), hxR]; ring
      have hWpos : 0 < W n := by
        have : 0 ≤ x * ((q : ℝ) - 1) * U n := by
          apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) hUn0
        by_contra hneg
        have : δ * W n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ0.le (not_lt.mp hneg)
        linarith
      have hxU : x * U n < δ := by
        have h1 : δ * W n ≤ δ * ((q : ℝ) - 1) := mul_le_mul_of_nonneg_left (hWhi n) hδ0.le
        have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
        have : x * U n * ((q : ℝ) - 1) < δ * ((q : ℝ) - 1) := by nlinarith
        exact lt_of_mul_lt_mul_right this hq1.le
      have hj0 : j = 0 := by
        by_contra hjne
        rcases lt_or_gt_of_ne hjne with hjneg | hjpos
        · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
          have h1 := hWhi (n + 1)
          rw [hW', hU'] at h1
          have hxW : 0 < x * W n := mul_pos (by linarith) hWpos
          have hxRU : 0 ≤ R * (x * U n) := mul_nonneg hR0.le (mul_nonneg (by linarith) hUn0)
          have hR2q : (q : ℝ) - 1 < R ^ 2 := by nlinarith
          nlinarith
        · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
          have h1 := hUlo (n + 1)
          rw [hU'] at h1
          have hRj : R ≤ R * j := by nlinarith
          have hδR : δ - R = -((q : ℝ) - 1) := by rw [hδ, hR]; ring
          linarith
      have hU1 : U (n + 1) = x * U n := by rw [hU', hj0]; simp
      refine ⟨by rw [hU1, hUn]; ring, by rw [hU1]; exact mul_nonneg (by linarith) hUn0, ?_⟩
      rw [hW', hU1]
      have h1 : 0 < x * (δ * W n - x * ((q : ℝ) - 1) * U n) := mul_pos (by linarith) (by linarith)
      have h2 : 0 ≤ δ * x * R * U n := by
        apply mul_nonneg (mul_nonneg (mul_nonneg hδ0.le (by linarith)) hR0.le) hUn0
      have hexp : δ * (x * W n + R * (x * U n)) - x * ((q : ℝ) - 1) * (x * U n)
          = x * (δ * W n - x * ((q : ℝ) - 1) * U n) + δ * x * R * U n := by ring
      linarith
  -- unbounded growth contradicts the upper bound
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((H + A) / δ ^ 2) (by linarith : (1 : ℝ) < x)
  have h1 := hUhi n
  rw [(step n).1] at h1
  have : (H + A) / δ ^ 2 * δ ^ 2 < x ^ n * δ ^ 2 := by
    apply mul_lt_mul_of_pos_right hn (by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at this
  linarith

end Pronic
