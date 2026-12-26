import Gaps.Tip

/-!
# Fixed-point arithmetic for weights and moments

All numbers are natural numbers with a common scale `U`. A record `Num` contains bounds for the parameter `t`
and its reciprocal, and linear bounds between moments and weights. The function `Num.dead` verifies that no
digit sequence has its weight in one interval and its moment in another one: it follows the recursion

`W (S g 1) = W g / t - g 0`,  `M (S g 1) = (M g - W g) / t`

over all possible digits, and stops at a violated linear bound. All other checks are built on it.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

/-- `p` holds for all numbers less than `n`. -/
def allB : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allB n p

theorem allB_iff {n : ℕ} {p : ℕ → Bool} : allB n p = true ↔ ∀ d < n, p d = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ d hd
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
      · exact h2 d h
      · rw [h]; exact h1
    · exact fun h => ⟨h n (Nat.lt_succ_self n), fun d hd => h d (hd.trans (Nat.lt_succ_self n))⟩

/-- The smaller one of two numbers. -/
def mn (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  unfold mn
  cases h : Nat.ble a b with
  | true => simp [min_eq_left (Nat.le_of_ble_eq_true h)]
  | false =>
    have : ¬ a ≤ b := fun h2 => by rw [Nat.ble_eq_true_of_le h2] at h; exact absurd h (by decide)
    simp [min_eq_right (not_le.1 this).le]

/-- The numbers used by the checks, with the scale `U`. -/
structure Num where
  U : ℕ
  /-- the largest digit -/
  B : ℕ
  /-- bounds for the parameter and for its reciprocal -/
  t1 : ℕ
  t2 : ℕ
  b1 : ℕ
  b2 : ℕ
  /-- pairs `(J, c)` with `J W ≤ M + c` -/
  Lo : List (ℕ × ℕ)
  /-- pairs `(J, c)` with `M ≤ J W + c` -/
  Up : List (ℕ × ℕ)
  /-- the bound for the remainders of tails, and the resulting bound for their moments -/
  Θ : ℕ
  Q : ℕ
  /-- the error allowed in the weights -/
  e : ℕ
  /-- a bound for all moments -/
  Y : ℕ

namespace Num

variable (N : Num)

/-- One of the linear bounds is violated. -/
def base (X1 X2 Y1 Y2 : ℕ) : Bool :=
  N.Lo.any (fun p => Nat.blt (mn Y2 N.Y + p.2) (p.1 * X1)) || N.Up.any (fun p => Nat.blt (p.1 * X2 + p.2) Y1)

/-- No digit sequence has weight in `[X1, X2]` and moment in `[Y1, Y2]`. -/
def dead : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, X1, X2, Y1, Y2 => N.base X1 X2 Y1 Y2
  | f + 1, X1, X2, Y1, Y2 => N.base X1 X2 Y1 Y2 ||
      allB (N.B + 1) fun d => Nat.blt (N.b2 * X2 / N.U + 1) (d * N.U) ||
        dead f (N.b1 * X1 / N.U - d * N.U) (N.b2 * X2 / N.U + 1 - d * N.U)
          (N.b1 * (Y1 - X2) / N.U) (N.b2 * (Y2 - X1) / N.U + 1)

end Num

noncomputable section

/-- `N` is valid at the parameter `t`, for remainders at most `θ` and errors at most `ε`. -/
structure Num.Ok (N : Num) (θ ε t : ℝ) : Prop where
  U0 : 0 < N.U
  t0 : 0 < t
  tl : t < 1
  ht1 : (N.t1 : ℝ) ≤ t * N.U
  ht2 : t * N.U ≤ N.t2
  hb1 : (N.b1 : ℝ) * t ≤ N.U
  hb2 : (N.U : ℝ) ≤ N.b2 * t
  lo : ∀ p ∈ N.Lo, ∀ g, Dig N.B g → (p.1 : ℝ) * (N.U * W g t) ≤ N.U * M g t + p.2
  up : ∀ p ∈ N.Up, ∀ g, Dig N.B g → N.U * M g t ≤ (p.1 : ℝ) * (N.U * W g t) + p.2
  hΘ : N.U * θ ≤ N.Θ
  hQ : N.U * (θ / (1 - t)) ≤ N.Q
  he : N.U * ε ≤ N.e
  hY : ∀ g, Dig N.B g → N.U * M g t ≤ N.Y

namespace Num

variable {N : Num} {θ ε t : ℝ} {g : ℕ → ℤ}

theorem div_le' {a b : ℕ} {x : ℝ} (hb : 0 < b) (h : (a : ℝ) ≤ x * b) : ((a / b : ℕ) : ℝ) ≤ x := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine Nat.cast_div_le.trans ?_
  rwa [div_le_iff₀ hb']

theorem le_div' {a b : ℕ} {x : ℝ} (hb : 0 < b) (h : x * b ≤ a) : x ≤ ((a / b + 1 : ℕ) : ℝ) := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 : (a : ℝ) < ((a / b + 1 : ℕ) : ℝ) * b := by
    exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self (a / b)) hb
  exact le_of_mul_le_mul_right (h.trans h2.le) hb'

/-- Truncated subtraction of a lower bound of a nonnegative number. -/
theorem sub_le' {a b : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : (a : ℝ) ≤ x + b) : ((a - b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with h2 | h2
  · rw [Nat.cast_sub h2]; linarith
  · rw [Nat.sub_eq_zero_of_le h2]; simpa using hx

/-- Multiplication of a lower bound by the reciprocal of `t`. -/
theorem Ok.mul_b1 (h : N.Ok θ ε t) {X : ℕ} {x : ℝ} (hx : (X : ℝ) ≤ t * x) :
    ((N.b1 * X / N.U : ℕ) : ℝ) ≤ x := by
  refine div_le' h.U0 ?_
  push_cast
  have h1 : (0 : ℝ) ≤ N.b1 := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hx h1
  have h3 : (0 : ℝ) ≤ x := by
    by_contra hn
    have := mul_neg_of_pos_of_neg h.t0 (not_le.1 hn)
    linarith [Nat.cast_nonneg (α := ℝ) X]
  have h4 := mul_le_mul_of_nonneg_right h.hb1 h3
  linarith

/-- Multiplication of an upper bound by the reciprocal of `t`. -/
theorem Ok.mul_b2 (h : N.Ok θ ε t) {X : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hx : t * x ≤ X) :
    x ≤ ((N.b2 * X / N.U + 1 : ℕ) : ℝ) := by
  refine le_div' h.U0 ?_
  push_cast
  have h1 : (0 : ℝ) ≤ N.b2 := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hx h1
  have h4 := mul_le_mul_of_nonneg_right h.hb2 h0
  linarith

/-- Multiplication of a lower bound by `t`. -/
theorem Ok.mul_t1 (h : N.Ok θ ε t) {X : ℕ} {x : ℝ} (hx : (X : ℝ) ≤ x) :
    ((N.t1 * X / N.U : ℕ) : ℝ) ≤ t * x := by
  refine div_le' h.U0 ?_
  push_cast
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  have h2 : (N.t1 : ℝ) * X ≤ (t * N.U) * x :=
    mul_le_mul h.ht1 hx (Nat.cast_nonneg _) (mul_nonneg h.t0.le hU.le)
  linarith

/-- Multiplication of an upper bound by `t`. -/
theorem Ok.mul_t2 (h : N.Ok θ ε t) {X : ℕ} {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) :
    t * x ≤ ((N.t2 * X / N.U + 1 : ℕ) : ℝ) := by
  refine le_div' h.U0 ?_
  push_cast
  have h2 : (t * N.U) * x ≤ (N.t2 : ℝ) * X := mul_le_mul h.ht2 hx h0 (Nat.cast_nonneg _)
  linarith

/-- The weight and the moment of `g`, with the scale `U`, lie in the given intervals. -/
def In (N : Num) (t : ℝ) (g : ℕ → ℤ) (X1 X2 Y1 Y2 : ℕ) : Prop :=
  (X1 : ℝ) ≤ N.U * W g t ∧ N.U * W g t ≤ X2 ∧ (Y1 : ℝ) ≤ N.U * M g t ∧ N.U * M g t ≤ Y2

theorem Ok.not_base (h : N.Ok θ ε t) (hg : Dig N.B g) {X1 X2 Y1 Y2 : ℕ} (hi : In N t g X1 X2 Y1 Y2) :
    N.base X1 X2 Y1 Y2 ≠ true := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  intro hb
  simp only [base, Bool.or_eq_true, List.any_eq_true, Nat.blt_eq] at hb
  rcases hb with ⟨p, hp, hlt⟩ | ⟨p, hp, hlt⟩
  · have h5 := h.lo p hp g hg
    have h6 : ((mn Y2 N.Y + p.2 : ℕ) : ℝ) < ((p.1 * X1 : ℕ) : ℝ) := by exact_mod_cast hlt
    rw [mn_eq, Nat.cast_add, Nat.cast_min, Nat.cast_mul] at h6
    have h7 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) p.1)
    have h8 := le_min h4 (h.hY g hg)
    linarith
  · have h5 := h.up p hp g hg
    have h6 : ((p.1 * X2 + p.2 : ℕ) : ℝ) < ((Y1 : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at h6
    have h7 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) p.1)
    linarith

/-- The first digit of a sequence, as a natural number. -/
theorem dig_toNat {B : ℕ} (hg : Dig B g) (j : ℕ) : ∃ d : ℕ, d < B + 1 ∧ g j = d := by
  have h := hg j
  exact ⟨(g j).toNat, by omega, by omega⟩

/-- One step of the recursion. -/
theorem Ok.step (h : N.Ok θ ε t) (hg : Dig N.B g) {X1 X2 Y1 Y2 : ℕ} (hi : In N t g X1 X2 Y1 Y2) {d : ℕ}
    (hd : g 0 = d) : ¬ (N.b2 * X2 / N.U + 1 < d * N.U) ∧
      In N t (S g 1) (N.b1 * X1 / N.U - d * N.U) (N.b2 * X2 / N.U + 1 - d * N.U)
        (N.b1 * (Y1 - X2) / N.U) (N.b2 * (Y2 - X1) / N.U + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hi
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  have hW := W_step hg.bdd h.t0 h.tl
  have hM := M_step hg.bdd h.t0 h.tl
  have hd' : ((g 0 : ℤ) : ℝ) = d := by rw [hd]; simp
  rw [hd'] at hW
  have hW0 := W_nonneg (hg.shift 1) h.t0
  have hM0 := M_nonneg (hg.shift 1) h.t0
  have e1 : N.U * W g t = t * (N.U * d + N.U * W (S g 1) t) := by rw [hW]; ring
  have e2 : N.U * M g t - N.U * W g t = t * (N.U * M (S g 1) t) := by rw [hM]; ring
  have a1 : ((N.b1 * X1 / N.U : ℕ) : ℝ) ≤ N.U * d + N.U * W (S g 1) t := h.mul_b1 (by rw [← e1]; exact h1)
  have a2 : N.U * d + N.U * W (S g 1) t ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) :=
    h.mul_b2 (by positivity) (by rw [← e1]; exact h2)
  have hle : d * N.U ≤ N.b2 * X2 / N.U + 1 := by
    have : ((d * N.U : ℕ) : ℝ) ≤ ((N.b2 * X2 / N.U + 1 : ℕ) : ℝ) := by
      push_cast at a2 ⊢
      linarith [mul_nonneg hU.le hW0]
    exact_mod_cast this
  have hXY : X1 ≤ Y2 := by
    have : (X1 : ℝ) ≤ Y2 := by
      have := mul_nonneg h.t0.le (mul_nonneg hU.le hM0)
      linarith
    exact_mod_cast this
  refine ⟨not_lt.2 hle, sub_le' (mul_nonneg hU.le hW0) (by push_cast at a1 ⊢; linarith), ?_, ?_, ?_⟩
  · rw [Nat.cast_sub hle]; push_cast at a2 ⊢; linarith
  · refine h.mul_b1 ?_
    rw [← e2]
    exact sub_le' (by rw [e2]; exact mul_nonneg h.t0.le (mul_nonneg hU.le hM0)) (by linarith)
  · refine h.mul_b2 (mul_nonneg hU.le hM0) ?_
    rw [← e2, Nat.cast_sub hXY]
    linarith

/-- **Soundness of `dead`.** -/
theorem Ok.not_dead (h : N.Ok θ ε t) (f : ℕ) : ∀ {g : ℕ → ℤ}, Dig N.B g → ∀ {X1 X2 Y1 Y2 : ℕ},
    N.dead f X1 X2 Y1 Y2 = true → ¬ In N t g X1 X2 Y1 Y2 := by
  induction f with
  | zero => intro g hg X1 X2 Y1 Y2 hd hi; exact h.not_base hg hi hd
  | succ f ih =>
    intro g hg X1 X2 Y1 Y2 hd hi
    rw [dead, Bool.or_eq_true] at hd
    rcases hd with hd | hd
    · exact h.not_base hg hi hd
    · obtain ⟨d, hdB, hgd⟩ := dig_toNat hg 0
      obtain ⟨h1, h2⟩ := h.step hg hi hgd
      have h3 := allB_iff.1 hd d hdB
      rw [Bool.or_eq_true, Nat.blt_eq] at h3
      rcases h3 with h3 | h3
      · exact h1 h3
      · exact ih (hg.shift 1) h3 h2

end Num

end

end Pronic.Gaps
