import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Pronic.OrbitBound

/-!
# Lemma 3.1: the pronic double-zero bound

If `f(z) = 1 - ∑_{k ≥ 1} dₖ zᵏ` has integer coefficients with `|dₖ| ≤ q(q-1)` and a real
double zero `t` with `|t| < 1`, then `|t| ≥ 1/q`. The double zero is stated through the two
series `f(t) = 0` and `f'(t) = 0`, the derivative taken termwise.
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Pronic

lemma summable_shift (c : ℕ → ℝ) (B : ℝ) (hc : ∀ k, |c k| ≤ B) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) : Summable (fun k : ℕ => c k * t ^ (k + 1)) := by
  refine Summable.of_norm_bounded (g := fun k => B * t * t ^ k)
    ((summable_geometric_of_lt_one ht0 ht1).mul_left (B * t)) ?_
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 _), pow_succ]
  calc |c k| * (t ^ k * t) ≤ B * (t ^ k * t) :=
        mul_le_mul_of_nonneg_right (hc k) (by positivity)
    _ = B * t * t ^ k := by ring

lemma summable_shift_nat (c : ℕ → ℝ) (B : ℝ) (hc : ∀ k, |c k| ≤ B) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) : Summable (fun k : ℕ => (k : ℝ) * c k * t ^ (k + 1)) := by
  have hs : Summable (fun k : ℕ => (k : ℝ) ^ 1 * t ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1)
  refine Summable.of_norm_bounded (g := fun k => B * t * ((k : ℝ) ^ 1 * t ^ k)) (hs.mul_left (B * t)) ?_
  intro k
  change _ ≤ B * t * ((k : ℝ) ^ 1 * t ^ k)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _), Nat.abs_cast, pow_succ,
    pow_one]
  calc (k : ℝ) * |c k| * (t ^ k * t) ≤ (k : ℝ) * B * (t ^ k * t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc k) (Nat.cast_nonneg k)) (by positivity)
    _ = B * t * ((k : ℝ) * t ^ k) := by ring

/-- The bound for a positive double zero. -/
theorem bound_pos (q : ℕ) (hq : 2 ≤ q) (d : ℕ → ℤ)
    (hd : ∀ k, |(d k : ℝ)| ≤ (q : ℝ) * (q - 1)) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hval : ∑' k : ℕ, (d (k + 1) : ℝ) * t ^ (k + 1) = 1)
    (hder : ∑' k : ℕ, ((k : ℝ) + 1) * d (k + 1) * t ^ k = 0) :
    1 / (q : ℝ) ≤ t := by
  by_contra hlt
  have hlt' : t < 1 / (q : ℝ) := not_le.mp hlt
  have hq0 : (0 : ℝ) < q := by have : (2 : ℝ) ≤ q := by exact_mod_cast hq
                               linarith
  set H : ℝ := (q : ℝ) * (q - 1) with hH
  set x : ℝ := 1 / t with hxdef
  have htq : t * q < 1 := by have := (lt_div_iff₀ hq0).mp hlt'; linarith
  have hxq : (q : ℝ) < x := by rw [hxdef, lt_div_iff₀ ht0]; linarith
  have ht' : t ≠ 0 := ht0.ne'
  have h1t : (1 : ℝ) - t ≠ 0 := by linarith
  let P : ℕ → ℝ := fun n => ∑' k : ℕ, (d (n + k + 1) : ℝ) * t ^ (k + 1)
  let V : ℕ → ℝ := fun n => ∑' k : ℕ, -((k : ℝ) * d (n + k + 1) * t ^ (k + 1))
  have hsP : ∀ n, Summable (fun k : ℕ => (d (n + k + 1) : ℝ) * t ^ (k + 1)) :=
    fun n => summable_shift (fun k => (d (n + k + 1) : ℝ)) H (fun k => hd _) ht0.le ht1
  have hsV : ∀ n, Summable (fun k : ℕ => (k : ℝ) * d (n + k + 1) * t ^ (k + 1)) :=
    fun n => summable_shift_nat (fun k => (d (n + k + 1) : ℝ)) H (fun k => hd _) ht0.le ht1
  -- initial values
  have hP0 : P 0 = 1 := by
    show ∑' k : ℕ, (d (0 + k + 1) : ℝ) * t ^ (k + 1) = 1
    simp only [zero_add]; exact hval
  have hV0 : V 0 = 1 := by
    show ∑' k : ℕ, -((k : ℝ) * d (0 + k + 1) * t ^ (k + 1)) = 1
    simp only [zero_add]
    rw [tsum_neg]
    have h1 : ∑' k : ℕ, ((k : ℝ) + 1) * d (k + 1) * t ^ (k + 1) = 0 := by
      have e : (fun k : ℕ => ((k : ℝ) + 1) * d (k + 1) * t ^ (k + 1))
          = fun k : ℕ => t * (((k : ℝ) + 1) * d (k + 1) * t ^ k) := by funext k; ring
      rw [e, tsum_mul_left, hder, mul_zero]
    have hs1 : Summable (fun k : ℕ => (k : ℝ) * d (k + 1) * t ^ (k + 1)) := by
      simpa using hsV 0
    have hs2 : Summable (fun k : ℕ => (d (k + 1) : ℝ) * t ^ (k + 1)) := by simpa using hsP 0
    have h2 : ∑' k : ℕ, ((k : ℝ) + 1) * d (k + 1) * t ^ (k + 1)
        = ∑' k : ℕ, (k : ℝ) * d (k + 1) * t ^ (k + 1) + ∑' k : ℕ, (d (k + 1) : ℝ) * t ^ (k + 1) := by
      rw [← Summable.tsum_add hs1 hs2]
      apply tsum_congr; intro k; ring
    rw [h2, hval] at h1
    linarith
  -- recursions
  have hPrec : ∀ n, P n = (d (n + 1) : ℝ) * t + t * P (n + 1) := by
    intro n
    have h : P n = (d (n + 0 + 1) : ℝ) * t ^ (0 + 1)
        + ∑' k : ℕ, (d (n + (k + 1) + 1) : ℝ) * t ^ (k + 1 + 1) := (hsP n).tsum_eq_zero_add
    rw [h]
    have h2 : ∑' k : ℕ, (d (n + (k + 1) + 1) : ℝ) * t ^ (k + 1 + 1) = t * P (n + 1) := by
      rw [← tsum_mul_left]
      apply tsum_congr; intro k
      rw [show n + (k + 1) + 1 = n + 1 + k + 1 by ring]; ring
    rw [h2]; simp
  have hVrec : ∀ n, V n = t * (V (n + 1) - P (n + 1)) := by
    intro n
    have h : V n = -((((0 : ℕ) : ℝ)) * d (n + 0 + 1) * t ^ (0 + 1))
        + ∑' k : ℕ, -((((k + 1 : ℕ)) : ℝ) * d (n + (k + 1) + 1) * t ^ (k + 1 + 1)) :=
      ((hsV n).neg).tsum_eq_zero_add
    rw [h]
    have h2 : ∑' k : ℕ, -((((k + 1 : ℕ)) : ℝ) * d (n + (k + 1) + 1) * t ^ (k + 1 + 1))
        = t * (V (n + 1) - P (n + 1)) := by
      have e : (fun k : ℕ => -((((k + 1 : ℕ)) : ℝ) * d (n + (k + 1) + 1) * t ^ (k + 1 + 1)))
          = fun k : ℕ => t * (-((k : ℝ) * d (n + 1 + k + 1) * t ^ (k + 1))
              - (d (n + 1 + k + 1) : ℝ) * t ^ (k + 1)) := by
        funext k; rw [show n + (k + 1) + 1 = n + 1 + k + 1 by ring]; push_cast; ring
      rw [e, tsum_mul_left, Summable.tsum_sub ((hsV (n + 1)).neg) (hsP (n + 1))]
    rw [h2]; simp
  have hPs : ∀ n, P (n + 1) = x * P n - d (n + 1) := by
    intro n; rw [hPrec n, hxdef]; field_simp <;> ring
  have hVs : ∀ n, V (n + 1) = x * V n + P (n + 1) := by
    intro n; rw [hVrec n, hxdef]; field_simp <;> ring
  -- bounds
  have hx1 : x - 1 = (1 - t) / t := by rw [hxdef]; field_simp
  have hPb : ∀ n, |P n| ≤ H / (x - 1) := by
    intro n
    have hg : Summable (fun k : ℕ => H * t ^ (k + 1)) := by
      have e : (fun k : ℕ => H * t ^ (k + 1)) = fun k => (H * t) * t ^ k := by funext k; ring
      rw [e]; exact (summable_geometric_of_lt_one ht0.le ht1).mul_left _
    have hle : ∀ k, ‖(d (n + k + 1) : ℝ) * t ^ (k + 1)‖ ≤ H * t ^ (k + 1) := by
      intro k; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0.le (k + 1))]
      exact mul_le_mul_of_nonneg_right (hd _) (by positivity)
    have hn : Summable (fun k : ℕ => ‖(d (n + k + 1) : ℝ) * t ^ (k + 1)‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle hg
    have hgeo : ∑' k : ℕ, H * t ^ (k + 1) = H * t / (1 - t) := by
      have e : (fun k : ℕ => H * t ^ (k + 1)) = fun k => (H * t) * t ^ k := by funext k; ring
      rw [e, tsum_mul_left, tsum_geometric_of_lt_one ht0.le ht1]; field_simp
    calc |P n| = ‖P n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(d (n + k + 1) : ℝ) * t ^ (k + 1)‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' k : ℕ, H * t ^ (k + 1) := Summable.tsum_le_tsum hle hn hg
      _ = H * t / (1 - t) := hgeo
      _ = H / (x - 1) := by rw [hx1]; field_simp
  have hVb : ∀ n, |V n| ≤ H / (x - 1) ^ 2 := by
    intro n
    have hnt : ‖t‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
    have hg : Summable (fun k : ℕ => H * t * ((k : ℝ) * t ^ k)) := by
      have := (summable_pow_mul_geometric_of_norm_lt_one 1 hnt).mul_left (H * t)
      simpa using this
    have hle : ∀ k : ℕ, ‖-((k : ℝ) * d (n + k + 1) * t ^ (k + 1))‖ ≤ H * t * ((k : ℝ) * t ^ k) := by
      intro k
      rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (pow_nonneg ht0.le (k + 1))]
      calc (k : ℝ) * |(d (n + k + 1) : ℝ)| * t ^ (k + 1) ≤ (k : ℝ) * H * t ^ (k + 1) := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd _) (Nat.cast_nonneg k))
              (by positivity)
        _ = H * t * ((k : ℝ) * t ^ k) := by ring
    have hn : Summable (fun k : ℕ => ‖-((k : ℝ) * d (n + k + 1) * t ^ (k + 1))‖) :=
      Summable.of_nonneg_of_le (fun k => norm_nonneg _) hle hg
    have hgeo : ∑' k : ℕ, H * t * ((k : ℝ) * t ^ k) = H * t * (t / (1 - t) ^ 2) := by
      rw [tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnt]
    calc |V n| = ‖V n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖-((k : ℝ) * d (n + k + 1) * t ^ (k + 1))‖ := norm_tsum_le_tsum_norm hn
      _ ≤ ∑' k : ℕ, H * t * ((k : ℝ) * t ^ k) := Summable.tsum_le_tsum hle hn hg
      _ = H * t * (t / (1 - t) ^ 2) := hgeo
      _ = H / (x - 1) ^ 2 := by rw [hx1]; field_simp <;> ring
  exact no_bounded_orbit q hq x hxq d hd P V hP0 hV0 hPs hVs hPb hVb

/-- **Lemma 3.1 (pronic double-zero bound).** Let `q ≥ 2`. If `f(z) = 1 - ∑_{k≥1} dₖ zᵏ`
has integer coefficients with `|dₖ| ≤ q(q-1)` and a real double zero `t` in `(-1, 1)`,
that is `∑_{k≥1} dₖ tᵏ = 1` and `∑_{k≥1} k dₖ tᵏ⁻¹ = 0`, then `|t| ≥ 1/q`. -/
theorem pronic_double_zero_bound (q : ℕ) (hq : 2 ≤ q) (d : ℕ → ℤ)
    (hd : ∀ k, |(d k : ℝ)| ≤ (q : ℝ) * (q - 1)) (t : ℝ) (ht : |t| < 1)
    (hval : ∑' k : ℕ, (d (k + 1) : ℝ) * t ^ (k + 1) = 1)
    (hder : ∑' k : ℕ, ((k : ℝ) + 1) * d (k + 1) * t ^ k = 0) :
    1 / (q : ℝ) ≤ |t| := by
  rcases lt_trichotomy t 0 with hneg | hzero | hpos
  · -- replace f(z) by f(-z)
    let d' : ℕ → ℤ := fun k => (-1) ^ k * d k
    have hd' : ∀ k, |(d' k : ℝ)| ≤ (q : ℝ) * (q - 1) := by
      intro k; simp only [d']; push_cast
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hd k
    have ht1 : -t < 1 := by have := neg_abs_le t; rw [abs_of_neg hneg] at ht; linarith
    have hval' : ∑' k : ℕ, (d' (k + 1) : ℝ) * (-t) ^ (k + 1) = 1 := by
      rw [← hval]; apply tsum_congr; intro k; simp only [d']; push_cast
      have hm : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [neg_pow t (k + 1)]
      linear_combination ((d (k + 1) : ℝ) * t ^ (k + 1)) * hm
    have hder' : ∑' k : ℕ, ((k : ℝ) + 1) * d' (k + 1) * (-t) ^ k = 0 := by
      have e : (fun k : ℕ => ((k : ℝ) + 1) * d' (k + 1) * (-t) ^ k)
          = fun k : ℕ => -(((k : ℝ) + 1) * d (k + 1) * t ^ k) := by
        funext k; simp only [d']; push_cast
        have hm : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
        rw [neg_pow t k]
        linear_combination (-((k : ℝ) + 1) * d (k + 1) * t ^ k) * hm
      rw [e, tsum_neg, hder, neg_zero]
    have := bound_pos q hq d' hd' (-t) (by linarith) ht1 hval' hder'
    rw [abs_of_neg hneg]; exact this
  · exfalso; subst hzero
    simp at hval
  · have ht1 : t < 1 := by rw [abs_of_pos hpos] at ht; exact ht
    rw [abs_of_pos hpos]
    exact bound_pos q hq d hd t hpos ht1 hval hder

end Pronic
