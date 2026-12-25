import Pronic.Branching

/-!
# The heights 9 and 25, and all heights next to a square

The two branching tables for the heights 9 and 25 (Propositions 6.9 and S4.10 of the paper and its
supplement) and `square_anchor`: for `q ≥ 3` and `h ∈ {q² - 2, q² - 1, q²}`, the core `𝒞_h` has
arbitrarily small clopen parts next to a point of `(1/(q+1), 1/q)`.
-/

open Filter Topology Set
open Pronic.Live (child V X tail Pinf)

namespace Pronic.Cascade

noncomputable section

/-! ### An upper bound for the maximum of a prefix -/

theorem pow_tangent {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) (k : ℕ) :
    w ^ (k + 1) + (k + 1) * w ^ k * (z - w) ≤ z ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hz
    have h2 : 0 ≤ ((k : ℝ) + 1) * w ^ k * (z - w) ^ 2 := by positivity
    have e : z * (w ^ (k + 1) + (k + 1) * w ^ k * (z - w)) =
        w ^ (k + 1 + 1) + (((k + 1 : ℕ) : ℝ) + 1) * w ^ (k + 1) * (z - w) +
          ((k : ℝ) + 1) * w ^ k * (z - w) ^ 2 := by push_cast; ring
    have e2 : z ^ (k + 1 + 1) = z * z ^ (k + 1) := by ring
    rw [e2]
    linarith

/-- The series `f_σ + x z^n` whose sign decides whether `max β U_σ ≤ x`, and its derivative. -/
def tanA (q m x : ℝ) (P : ℕ → ℤ) (L : ℕ) (w : ℝ) : ℝ :=
  1 - 2 * q * w + m * (w ^ 2 / (1 - w)) + ∑ i ∈ Finset.range L, (P i : ℝ) * w ^ (i + 2) + x * w ^ (L + 2)

def tanB (q m x : ℝ) (P : ℕ → ℤ) (L : ℕ) (w : ℝ) : ℝ :=
  -2 * q + m * ((2 * w - w ^ 2) / (1 - w) ^ 2) +
    ∑ i ∈ Finset.range L, (P i : ℝ) * ((i + 2) * w ^ (i + 1)) + x * ((L + 2) * w ^ (L + 1))

theorem tan_le {q m x : ℝ} {P : ℕ → ℤ} {L : ℕ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hP : ∀ i < L, 0 ≤ P i)
    {z w : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hw0 : 0 < w) (hw1 : w < 1) :
    tanA q m x P L w + tanB q m x P L w * (z - w) ≤ tanA q m x P L z := by
  have h1 : w ^ 2 / (1 - w) + (2 * w - w ^ 2) / (1 - w) ^ 2 * (z - w) ≤ z ^ 2 / (1 - z) := by
    have a1 : 0 < 1 - z := by linarith
    have a2 : 0 < 1 - w := by linarith
    have e : z ^ 2 / (1 - z) - (w ^ 2 / (1 - w) + (2 * w - w ^ 2) / (1 - w) ^ 2 * (z - w)) =
        (z - w) ^ 2 / ((1 - z) * (1 - w) ^ 2) := by
      field_simp
      ring
    have : 0 ≤ (z - w) ^ 2 / ((1 - z) * (1 - w) ^ 2) := by positivity
    linarith
  have h2 : ∀ k : ℕ, w ^ (k + 2) + (k + 2) * w ^ (k + 1) * (z - w) ≤ z ^ (k + 2) := fun k => by
    have := pow_tangent hz0.le hw0.le (k + 1)
    push_cast at this
    have e : ((k : ℝ) + 1 + 1) = k + 2 := by ring
    rw [e] at this
    exact this
  have h3 : ∑ i ∈ Finset.range L, (P i : ℝ) * w ^ (i + 2) +
      (∑ i ∈ Finset.range L, (P i : ℝ) * ((i + 2) * w ^ (i + 1))) * (z - w) ≤
      ∑ i ∈ Finset.range L, (P i : ℝ) * z ^ (i + 2) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have h4 : (0 : ℝ) ≤ P i := by exact_mod_cast hP i (Finset.mem_range.1 hi)
    have h5 := mul_le_mul_of_nonneg_left (h2 i) h4
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 hm
  have h5 := mul_le_mul_of_nonneg_left (h2 L) hx
  unfold tanA tanB
  linarith

/-- `β U_σ(β) ≤ x` on an interval, by one tangent line. -/
theorem X_le {q m x : ℝ} {P : ℕ → ℤ} {L : ℕ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hP : ∀ i < L, 0 ≤ P i)
    {b₁ b₂ w : ℝ} (hb1 : 1 < b₁) (hw0 : 0 < w) (hw1 : w < 1)
    (h1 : 0 ≤ tanA q m x P L w + tanB q m x P L w * (b₁⁻¹ - w))
    (h2 : 0 ≤ tanA q m x P L w + tanB q m x P L w * (b₂⁻¹ - w)) :
    ∀ c ∈ Icc b₁ b₂, X q m P L c ≤ x := by
  intro c hc
  have hc1 : 1 < c := lt_of_lt_of_le hb1 hc.1
  have hc0 : 0 < c := by linarith
  have hz0 : 0 < c⁻¹ := by positivity
  have hz1 : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc1
  have hz2 : c⁻¹ ≤ b₁⁻¹ := inv_anti₀ (by linarith) hc.1
  have hz3 : b₂⁻¹ ≤ c⁻¹ := inv_anti₀ hc0 hc.2
  have h3 : 0 ≤ tanA q m x P L c⁻¹ := by
    refine le_trans ?_ (tan_le hm hx hP hz0 hz1 hw0 hw1)
    rcases le_total 0 (tanB q m x P L w) with h | h
    · have := mul_le_mul_of_nonneg_left (sub_le_sub_right hz3 w) h
      linarith
    · have := mul_le_mul_of_nonpos_left (sub_le_sub_right hz2 w) h
      linarith
  have e : X q m P L c = x - c ^ (L + 2) * tanA q m x P L c⁻¹ := by
    rw [Live.X_closed hc0.ne']
    unfold tanA V
    have hp : c ^ (L + 2) * c⁻¹ ^ (L + 2) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow]
    have h4 : ∑ i ∈ Finset.range L, (P i : ℝ) * c⁻¹ ^ (i + 2) =
        c⁻¹ ^ 2 * ∑ i ∈ Finset.range L, (P i : ℝ) * c⁻¹ ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h5 : c ^ (L + 2) * (1 - 2 * q * c⁻¹ + m * (c⁻¹ ^ 2 / (1 - c⁻¹))) =
        -(c ^ L * (c * (2 * q - c) - m * c / (c - 1))) := by
      have : c - 1 ≠ 0 := by linarith
      have h6 : 1 - c⁻¹ = (c - 1) / c := by field_simp
      rw [h6]
      field_simp
      ring
    have h7 : c ^ (L + 2) * c⁻¹ ^ 2 = c ^ L := by
      rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow, mul_one]
    rw [h4]
    linear_combination h5 + x * hp + (∑ i ∈ Finset.range L, (P i : ℝ) * c⁻¹ ^ i) * h7
  rw [e]
  have : 0 ≤ c ^ (L + 2) * tanA q m x P L c⁻¹ := by positivity
  linarith

/-! ### The two tables -/

def p9 : Params := ⟨35236 / 10000, 35303 / 10000, 40000 / 25303, 2 / 1000, 58 / 100, 4⟩

def rows9 : List Row := [
  ⟨0, 48 / 1000, true, [], 3⟩, ⟨48 / 1000, 18 / 100, true, [3], 2⟩,
  ⟨18 / 100, 206 / 1000, false, [0, 0], 2⟩, ⟨206 / 1000, 2425 / 10000, true, [3, 2], 2⟩,
  ⟨2425 / 10000, 286 / 1000, false, [0, 0], 3⟩, ⟨286 / 1000, 446 / 1000, false, [0], 1⟩,
  ⟨446 / 1000, 48 / 100, false, [0, 1], 2⟩, ⟨48 / 100, 103 / 100, true, [], 4⟩,
  ⟨103 / 100, 157 / 100, false, [], 1⟩, ⟨157 / 100, 173 / 100, false, [1], 2⟩,
  ⟨173 / 100, 1773 / 1000, false, [1, 2], 2⟩, ⟨1773 / 1000, 18096 / 10000, true, [4, 4], 2⟩,
  ⟨18096 / 10000, 1853 / 1000, false, [1, 2], 3⟩, ⟨1853 / 1000, 201 / 100, false, [1], 3⟩,
  ⟨201 / 100, 20476 / 10000, false, [], 2⟩]

def p25 : Params := ⟨55102 / 10000, 55171 / 10000, 80000 / 45171, 2 / 1000, 77 / 100, 8⟩

def rows25 : List Row := [
  ⟨0, 23 / 100, true, [], 5⟩, ⟨23 / 100, 347 / 1000, true, [5], 4⟩,
  ⟨347 / 1000, 367 / 1000, false, [0, 1], 5⟩, ⟨367 / 1000, 5 / 10, false, [0], 2⟩,
  ⟨5 / 10, 11 / 10, true, [], 6⟩, ⟨11 / 10, 16 / 10, false, [], 1⟩,
  ⟨16 / 10, 21 / 10, true, [], 7⟩, ⟨21 / 10, 26 / 10, false, [], 2⟩,
  ⟨26 / 10, 31 / 10, true, [], 8⟩, ⟨31 / 10, 3765 / 1000, false, [], 3⟩,
  ⟨3765 / 1000, 3891 / 1000, true, [8], 7⟩, ⟨3891 / 1000, 3912 / 1000, false, [3, 4], 5⟩,
  ⟨3912 / 1000, 403 / 100, false, [3], 5⟩, ⟨403 / 100, 42482 / 10000, false, [], 4⟩]

theorem table9 : Table p9 rows9 where
  b1 := by norm_num [p9]
  b12 := by norm_num [p9]
  eps0 := by norm_num [p9]
  lam1 := by norm_num [p9]
  lim := by norm_num [p9]
  rows_ok := by decide +kernel
  cover := by decide +kernel

theorem table25 : Table p25 rows25 where
  b1 := by norm_num [p25]
  b12 := by norm_num [p25]
  eps0 := by norm_num [p25]
  lam1 := by norm_num [p25]
  lim := by norm_num [p25]
  rows_ok := by decide +kernel
  cover := by decide +kernel

/-- A start is obtained from three values of the prefix function and one tangent line. -/
theorem start_of {p : Params} {rows : List Row} (T : Table p rows) {q : ℕ} {m : ℤ} {pre : List ℤ}
    (hW : p.W = 2 * q - 2) (hm : 0 ≤ m) (N : ℤ) (hN1 : 1 ≤ N) (hN2 : N ≤ p.W) (hlam : 0 ≤ p.lam)
    (hd : ∀ i < pre.length, 0 ≤ pre.getD i 0 ∧ pre.getD i 0 ≤ p.W) (b₀ w : ℝ)
    (hb₀ : b₀ ∈ Icc (p.b₁ : ℝ) p.b₂) (hw0 : 0 < w) (hw1 : w < 1)
    (left : X q m (fun i => pre.getD i 0) pre.length p.b₁ < 0)
    (right : X q m (fun i => pre.getD i 0) pre.length p.b₂ < 0)
    (mid : (N : ℝ) + p.eps ≤ X q m (fun i => pre.getD i 0) pre.length b₀)
    (h1 : 0 ≤ tanA q m (N + p.lam) (fun i => pre.getD i 0) pre.length w +
      tanB q m (N + p.lam) (fun i => pre.getD i 0) pre.length w * ((p.b₁ : ℝ)⁻¹ - w))
    (h2 : 0 ≤ tanA q m (N + p.lam) (fun i => pre.getD i 0) pre.length w +
      tanB q m (N + p.lam) (fun i => pre.getD i 0) pre.length w * ((p.b₂ : ℝ)⁻¹ - w)) :
    Start p q m pre := by
  have b1 : (1 : ℝ) < p.b₁ := by exact_mod_cast T.b1
  have b12 : (p.b₁ : ℝ) ≤ p.b₂ := by exact_mod_cast T.b12.le
  have hW0 : (0 : ℝ) ≤ p.W := by exact_mod_cast (by omega : 0 ≤ p.W)
  have hP : ∀ n, (0 : ℝ) ≤ ((pre.getD n 0 : ℤ) : ℝ) ∧ ((pre.getD n 0 : ℤ) : ℝ) ≤ p.W := fun n => by
    by_cases h : n < pre.length
    · have := hd n h
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    · rw [List.getD_eq_default _ _ (not_lt.1 h)]
      simpa using hW0
  have hcont : ContinuousOn (X q m (fun i => pre.getD i 0) pre.length) (Icc (p.b₁ : ℝ) p.b₂) :=
    ((Live.X_reach (W := p.W) hP pre.length).continuousOn).mono fun x hx => lt_of_lt_of_le b1 hx.1
  obtain ⟨b, hb⟩ := exists_maxK b12 hcont
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hl : (0 : ℝ) ≤ p.lam := by exact_mod_cast hlam
  have hup := X_le (q := q) (m := m) (x := N + p.lam) (P := fun i => pre.getD i 0) (L := pre.length)
    (by exact_mod_cast hm) (by linarith) (fun i hi => (hd i hi).1) b1 hw0 hw1 h1 h2 b hb.1
  exact ⟨hW, hd, left, right, b, N, hb, hN1, hN2, by linarith [hb.2 b₀ hb₀], by linarith⟩

theorem height_9 : PartsBetween 9 3 := by
  have S : Start p9 3 (((3 : ℕ) : ℤ) ^ 2 - 2 * (3 : ℕ) + (2 : ℕ)) [1, 2, 2, 0, 2, 1, 2, 0, 0] := by
    refine start_of table9 (by norm_num [p9]) (by norm_num) 1 (by norm_num) (by norm_num [p9])
      (by norm_num [p9]) (by decide) (3527 / 1000) (283527 / 1000000) ?_ (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_
    · constructor <;> norm_num [p9]
    · norm_num [p9, X, child, V]
    · norm_num [p9, X, child, V]
    · norm_num [p9, X, child, V]
    · norm_num [p9, tanA, tanB, Finset.sum_range_succ]
    · norm_num [p9, tanA, tanB, Finset.sum_range_succ]
  have := branch_anchor table9 (q := 3) (k := 2) le_rfl le_rfl S (by norm_num [p9]) (by norm_num [p9])
    (by norm_num [p9]) (by norm_num [p9]) (by norm_num [p9])
  simpa using this

theorem height_25 : PartsBetween 25 5 := by
  have S : Start p25 5 (((5 : ℕ) : ℤ) ^ 2 - 2 * (5 : ℕ) + (2 : ℕ)) [3, 5, 1, 5, 0, 1, 1] := by
    refine start_of table25 (by norm_num [p25]) (by norm_num) 2 (by norm_num) (by norm_num [p25])
      (by norm_num [p25]) (by decide) (55137 / 10000) (181368 / 1000000) ?_ (by norm_num) (by norm_num)
      ?_ ?_ ?_ ?_ ?_
    · constructor <;> norm_num [p25]
    · norm_num [p25, X, child, V]
    · norm_num [p25, X, child, V]
    · norm_num [p25, X, child, V]
    · norm_num [p25, tanA, tanB, Finset.sum_range_succ]
    · norm_num [p25, tanA, tanB, Finset.sum_range_succ]
  have := branch_anchor table25 (q := 5) (k := 2) (by norm_num) le_rfl S (by norm_num [p25])
    (by norm_num [p25]) (by norm_num [p25]) (by norm_num [p25]) (by norm_num [p25])
  simpa using this

/-- For every `q ≥ 3`, at each of the heights `q² - 2`, `q² - 1`, `q²`, the core has arbitrarily small
clopen parts next to some point `t ∈ (1/(q+1), 1/q)`. -/
theorem square_anchor (q k : ℕ) (hq : 3 ≤ q) (hk : k ≤ 2) : PartsBetween (q ^ 2 - 2 + k) q := by
  rcases le_or_gt 8 q with h8 | h8
  · exact square_anchor_large q k h8 hk
  · interval_cases q <;> interval_cases k
    · exact height_7
    · exact height_8
    · exact height_9
    · exact height_14
    · exact height_15
    · exact height_16
    · exact height_23
    · exact height_24
    · exact height_25
    · exact height_34
    · exact height_35
    · exact height_36
    · exact height_47
    · exact height_48
    · exact height_49

end

end Pronic.Cascade
