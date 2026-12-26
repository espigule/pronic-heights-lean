import Gaps.Tails

/-!
# Greedy expansions

The greedy expansion of a number `q` in base `1/v` chooses every digit as large as possible. After the first
digit all its remainders are less than `1`. `cut` keeps finitely many of its digits.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {B : ℤ} {g e : ℕ → ℤ} {v q : ℝ}

/-- The first `k` terms of the weight. -/
def psum (g : ℕ → ℤ) (v : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, (g j : ℝ) * v ^ (j + 1)

theorem psum_succ (g : ℕ → ℤ) (v : ℝ) (k : ℕ) : psum g v (k + 1) = psum g v k + g k * v ^ (k + 1) :=
  Finset.sum_range_succ _ _

theorem psum_congr {k : ℕ} (h : ∀ j < k, g j = e j) : psum g v k = psum e v k :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

theorem W_eq_psum (hg : Bdd B g) (h0 : 0 < v) (h1 : v < 1) (k : ℕ) :
    W g v = psum g v k + v ^ k * W (S g k) v := by
  induction k with
  | zero => simp [psum]
  | succ k ih => rw [ih, psum_succ, W_shift hg h0 h1 k]; ring

theorem W_zero (v : ℝ) : W (fun _ => 0) v = 0 := by simp [W, rval]

/-- The remainders of the greedy expansion of `q`. -/
def rem (v q : ℝ) : ℕ → ℝ
  | 0 => q
  | j + 1 => rem v q j / v - ⌊rem v q j / v⌋

/-- The greedy digits. -/
def gd (v q : ℝ) (j : ℕ) : ℤ := ⌊rem v q j / v⌋

theorem rem_succ (v q : ℝ) (j : ℕ) : 0 ≤ rem v q (j + 1) ∧ rem v q (j + 1) < 1 :=
  ⟨sub_nonneg.2 (Int.floor_le _), by
    have := Int.lt_floor_add_one (rem v q j / v)
    simp only [rem]; linarith⟩

theorem rem_nonneg (hq : 0 ≤ q) (j : ℕ) : 0 ≤ rem v q j := by
  cases j with
  | zero => exact hq
  | succ j => exact (rem_succ v q j).1

theorem gd_mem (h0 : 0 < v) (hq : 0 ≤ q) {c : ℝ} (hc : 1 ≤ c) (hqc : q ≤ c) (hB : c < (B + 1) * v) (j : ℕ) :
    0 ≤ gd v q j ∧ gd v q j ≤ B := by
  have h2 : rem v q j ≤ c := by
    cases j with
    | zero => exact hqc
    | succ j => exact (rem_succ v q j).2.le.trans hc
  refine ⟨Int.floor_nonneg.2 (div_nonneg (rem_nonneg hq j) h0.le), ?_⟩
  have h3 : rem v q j / v < B + 1 := by rw [div_lt_iff₀ h0]; exact h2.trans_lt hB
  have h4 : gd v q j < B + 1 := Int.floor_lt.2 (by exact_mod_cast h3)
  omega

theorem psum_gd (h0 : 0 < v) (k : ℕ) : psum (gd v q) v k = q - v ^ k * rem v q k := by
  induction k with
  | zero => simp [psum, rem]
  | succ k ih =>
    rw [psum_succ, ih]
    simp only [rem, gd]
    field_simp
    ring

/-- The first `N` greedy digits. -/
def cut (v q : ℝ) (N : ℕ) : ℕ → ℤ := fun j => if j < N then gd v q j else 0

theorem cut_dig (hB : 0 ≤ B) (h : ∀ j, 0 ≤ gd v q j ∧ gd v q j ≤ B) (N : ℕ) : Dig B (cut v q N) := fun j => by
  simp only [cut]
  split_ifs
  · exact h j
  · exact ⟨le_rfl, hB⟩

theorem W_cut (hB : 0 ≤ B) (h : ∀ j, 0 ≤ gd v q j ∧ gd v q j ≤ B) (h0 : 0 < v) (h1 : v < 1) (N : ℕ) :
    W (cut v q N) v = q - v ^ N * rem v q N := by
  have h2 : S (cut v q N) N = fun _ => 0 := by
    funext j; simp [S, cut]
  rw [W_eq_psum (cut_dig hB h N).bdd h0 h1 N, h2, W_zero, mul_zero, add_zero,
    psum_congr (e := gd v q) (fun j hj => by simp [cut, hj]), psum_gd h0]

/-- The remainders of a sequence that begins with greedy digits. -/
theorem W_S_of_gd (hg : Bdd B g) (h0 : 0 < v) (h1 : v < 1) {k : ℕ} (h : ∀ j < k, g j = gd v q j) :
    W (S g k) v = rem v q k + (W g v - q) / v ^ k := by
  have h2 := W_eq_psum hg h0 h1 k
  rw [psum_congr h, psum_gd h0] at h2
  have := pow_pos h0 k
  field_simp
  linarith

end

end Pronic.Gaps
