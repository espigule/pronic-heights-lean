import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Why pronic numbers: the one-line computation

For an integer `p ≥ 2`, the series `f_p(z) = (1 - p z)^2/(1 - z) = 1 - (2p-1) z + (p-1)^2 ∑_{j≥2} zʲ`
vanishes at `1/p`. Lower its coefficient of `z^N` (`N ≥ 2`) by one and raise all later
coefficients to `h`; the value of the new series at `1/p` is `(h - p(p-1))/((p-1) p^N)`.
Its sign changes exactly at the pronic number `h = p(p-1)`.
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

namespace Pronic

/-- Coefficients of `f_p`. -/
def fp (p : ℕ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then -(2 * (p : ℝ) - 1) else ((p : ℝ) - 1) ^ 2

/-- Coefficients of `f_{p,N}`, the series of the paper with the coefficient of `z^N` of `f_p`
lowered by one and all later coefficients equal to `h`. -/
def fpN (p N : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then -(2 * (p : ℝ) - 1) else if j < N then ((p : ℝ) - 1) ^ 2
  else if j = N then ((p : ℝ) - 1) ^ 2 - 1 else h

/-- The perturbation `f_{p,N} - f_p`. -/
def pert (p N : ℕ) (h : ℝ) (j : ℕ) : ℝ :=
  if j < N then 0 else if j = N then -1 else h - ((p : ℝ) - 1) ^ 2

lemma fpN_eq (p N : ℕ) (hN : 2 ≤ N) (h : ℝ) (j : ℕ) : fpN p N h j = fp p j + pert p N h j := by
  unfold fpN fp pert
  by_cases h0 : j = 0
  · subst h0; simp; omega
  by_cases h1 : j = 1
  · subst h1; simp [show (1 : ℕ) < N by omega]
  by_cases hjN : j < N
  · simp [h0, h1, hjN]
  by_cases hj : j = N
  · subst hj; simp [h0, h1]; ring
  · simp [h0, h1, hjN, hj]

lemma summable_bdd (c : ℕ → ℝ) (B : ℝ) (hc : ∀ j, |c j| ≤ B) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun j : ℕ => c j * t ^ j) := by
  refine Summable.of_norm_bounded (g := fun j => B * t ^ j)
    ((summable_geometric_of_lt_one ht0 ht1).mul_left B) ?_
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 j)]
  exact mul_le_mul_of_nonneg_right (hc j) (pow_nonneg ht0 j)

theorem fp_value (p : ℕ) (hp : 2 ≤ p) : ∑' j : ℕ, fp p j * (1 / (p : ℝ)) ^ j = 0 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set t : ℝ := 1 / (p : ℝ) with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have ht1 : t < 1 := by rw [htdef, div_lt_one (by linarith)]; linarith
  have hB : ∀ j, |fp p j| ≤ 1 + (2 * (p : ℝ) - 1) + ((p : ℝ) - 1) ^ 2 := by
    intro j; unfold fp
    split_ifs
    · rw [abs_one]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by positivity)]; nlinarith
  have hs := summable_bdd (fp p) _ hB ht0 ht1
  rw [hs.tsum_eq_zero_add]
  have hs1 : Summable (fun j : ℕ => fp p (j + 1) * t ^ (j + 1)) := (summable_nat_add_iff 1).mpr hs
  rw [hs1.tsum_eq_zero_add]
  have e : (fun j : ℕ => fp p (j + 1 + 1) * t ^ (j + 1 + 1)) = fun j => ((p : ℝ) - 1) ^ 2 * t ^ 2 * t ^ j := by
    funext j; unfold fp; simp; ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpp : (p : ℝ) ≠ 0 := by linarith
  have ht : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  unfold fp; simp
  rw [htdef, ht]; field_simp; ring

theorem pert_value (p N : ℕ) (hp : 2 ≤ p) (h : ℝ) :
    ∑' j : ℕ, pert p N h j * (1 / (p : ℝ)) ^ j
      = (1 / (p : ℝ)) ^ N * (-1 + (h - ((p : ℝ) - 1) ^ 2) / ((p : ℝ) - 1)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set t : ℝ := 1 / (p : ℝ) with htdef
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have ht1 : t < 1 := by rw [htdef, div_lt_one (by linarith)]; linarith
  have hB : ∀ j, |pert p N h j| ≤ 1 + |h - ((p : ℝ) - 1) ^ 2| := by
    intro j; unfold pert
    split_ifs
    · simp; positivity
    · simp
    · linarith [abs_nonneg (h - ((p : ℝ) - 1) ^ 2)]
  have hs := summable_bdd (pert p N h) _ hB ht0 ht1
  rw [← hs.sum_add_tsum_nat_add N]
  have hfin : ∑ i ∈ Finset.range N, pert p N h i * t ^ i = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    have : i < N := Finset.mem_range.mp hi
    simp [pert, this]
  rw [hfin, zero_add]
  have hsN : Summable (fun i : ℕ => pert p N h (i + N) * t ^ (i + N)) := (summable_nat_add_iff N).mpr hs
  rw [hsN.tsum_eq_zero_add]
  have e : (fun i : ℕ => pert p N h (i + 1 + N) * t ^ (i + 1 + N))
      = fun i => (h - ((p : ℝ) - 1) ^ 2) * t ^ N * t * t ^ i := by
    funext i
    have h1 : ¬ (i + 1 + N < N) := by omega
    have h2 : ¬ (i + 1 + N = N) := by omega
    simp only [pert, h1, h2, ite_false]
    ring
  rw [e, tsum_mul_left, tsum_geometric_of_lt_one ht0 ht1]
  simp only [pert, zero_add, lt_irrefl, ite_false, ite_true]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpp : (p : ℝ) ≠ 0 := by linarith
  have ht : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  rw [htdef, ht]; field_simp <;> ring

/-- **The one-line computation.** -/
theorem one_line (p N : ℕ) (hp : 2 ≤ p) (hN : 2 ≤ N) (h : ℝ) :
    ∑' j : ℕ, fpN p N h j * (1 / (p : ℝ)) ^ j = (h - p * (p - 1)) / ((p - 1) * p ^ N) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have ht0 : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  have ht1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hB1 : ∀ j, |fp p j| ≤ 1 + (2 * (p : ℝ) - 1) + ((p : ℝ) - 1) ^ 2 := by
    intro j; unfold fp
    split_ifs
    · rw [abs_one]; nlinarith
    · rw [abs_neg, abs_of_nonneg (by linarith)]; nlinarith
    · rw [abs_of_nonneg (by positivity)]; nlinarith
  have hB2 : ∀ j, |pert p N h j| ≤ 1 + |h - ((p : ℝ) - 1) ^ 2| := by
    intro j; unfold pert
    split_ifs
    · simp; positivity
    · simp
    · linarith [abs_nonneg (h - ((p : ℝ) - 1) ^ 2)]
  have e : (fun j : ℕ => fpN p N h j * (1 / (p : ℝ)) ^ j)
      = fun j => fp p j * (1 / (p : ℝ)) ^ j + pert p N h j * (1 / (p : ℝ)) ^ j := by
    funext j; rw [fpN_eq p N hN h j]; ring
  rw [e, Summable.tsum_add (summable_bdd _ _ hB1 ht0 ht1) (summable_bdd _ _ hB2 ht0 ht1),
    fp_value p hp, pert_value p N hp h, zero_add]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpp : (p : ℝ) ≠ 0 := by linarith
  have hpN : (p : ℝ) ^ N ≠ 0 := pow_ne_zero _ hpp
  rw [div_pow, one_pow]
  field_simp
  ring

/-- The sign of the perturbed value is the sign of `h - p(p-1)`. -/
theorem one_line_sign (p N : ℕ) (hp : 2 ≤ p) (hN : 2 ≤ N) (h : ℝ) :
    0 < ∑' j : ℕ, fpN p N h j * (1 / (p : ℝ)) ^ j ↔ (p : ℝ) * (p - 1) < h := by
  rw [one_line p N hp hN h]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hden : 0 < ((p : ℝ) - 1) * (p : ℝ) ^ N := by
    apply mul_pos (by linarith) (pow_pos (by linarith) N)
  rw [div_pos_iff_of_pos_right hden]
  constructor <;> intro h' <;> linarith

end Pronic
