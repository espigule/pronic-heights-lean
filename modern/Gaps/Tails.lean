import Pronic.RealTraces

/-!
# Weights and moments of digit sequences

A digit sequence is a function `g : ℕ → ℤ` with values in `[0, B]`. At a parameter `t ∈ (0,1)` it has the
weight `W g t = ∑ gⱼ t^(j+1)` and the moment `M g t = ∑ (j+1) gⱼ t^(j+1)`. Both satisfy a one-step recursion
under the shift `S g k`, on which all estimates and all finite checks rest:

`W g = t (g 0 + W (S g 1))`,  `M g = W g + t M (S g 1)`.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

/-- Clear denominators and compare the two sides. -/
macro "field_ring" : tactic => `(tactic| (field_simp <;> ring))

noncomputable section

/-- All digits lie in `[0, B]`. -/
def Dig (B : ℤ) (g : ℕ → ℤ) : Prop := ∀ j, 0 ≤ g j ∧ g j ≤ B

/-- The sequence without its first `k` digits. -/
def S (g : ℕ → ℤ) (k : ℕ) : ℕ → ℤ := fun j => g (j + k)

/-- The weight `∑ gⱼ t^(j+1)`. -/
def W (g : ℕ → ℤ) (t : ℝ) : ℝ := t * rval g t

/-- The moment `∑ (j+1) gⱼ t^(j+1)`. -/
def M (g : ℕ → ℤ) (t : ℝ) : ℝ := t * (rder g t + rval g t)

variable {B : ℤ} {g : ℕ → ℤ} {t : ℝ}

theorem Dig.bdd (h : Dig B g) : Bdd B g := fun j => abs_le.2 ⟨by have := h j; omega, (h j).2⟩

theorem Dig.shift (h : Dig B g) (k : ℕ) : Dig B (S g k) := fun j => h (j + k)

@[simp] theorem S_zero (g : ℕ → ℤ) : S g 0 = g := rfl

theorem S_S (g : ℕ → ℤ) (k l : ℕ) : S (S g k) l = S g (k + l) := by
  funext j; simp only [S]; congr 1; omega

theorem S_apply (g : ℕ → ℤ) (k j : ℕ) : S g k j = g (j + k) := rfl

theorem bdd_S (h : Bdd B g) (k : ℕ) : Bdd B (S g k) := fun j => h (j + k)

theorem rval_step (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) :
    rval g t = g 0 + W (S g 1) t := by
  rw [rval_cons h h0 h1, W, rval, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  simp only [S]; ring

theorem W_step (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) : W g t = t * (g 0 + W (S g 1) t) := by
  rw [W, rval_step h h0 h1]

theorem rder_step (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) : rder g t = M (S g 1) t := by
  have s := summable_rder h h0 h1
  have hb := bdd_S h 1
  unfold M rder rval
  rw [s.tsum_eq_zero_add, ← (summable_rder hb h0 h1).tsum_add (summable_rval hb h0 h1), ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  refine tsum_congr fun i => ?_
  simp only [S]; push_cast; ring

theorem M_step (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) : M g t = W g t + t * M (S g 1) t := by
  rw [M, rder_step h h0 h1, W]; ring

theorem W_shift (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) (k : ℕ) :
    W (S g k) t = t * (g k + W (S g (k + 1)) t) := by
  have := W_step (bdd_S h k) h0 h1
  rwa [S_S, S_apply, Nat.zero_add] at this

theorem M_shift (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) (k : ℕ) :
    M (S g k) t = W (S g k) t + t * M (S g (k + 1)) t := by
  have := M_step (bdd_S h k) h0 h1
  rwa [S_S] at this

/-! ### Bounds -/

theorem rval_nonneg (h : Dig B g) (h0 : 0 < t) : 0 ≤ rval g t :=
  tsum_nonneg fun n => mul_nonneg (by exact_mod_cast (h n).1) (pow_nonneg h0.le n)

theorem rder_nonneg (h : Dig B g) (h0 : 0 < t) : 0 ≤ rder g t :=
  tsum_nonneg fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (by exact_mod_cast (h n).1))
    (pow_nonneg h0.le n)

theorem W_nonneg (h : Dig B g) (h0 : 0 < t) : 0 ≤ W g t := mul_nonneg h0.le (rval_nonneg h h0)

theorem M_nonneg (h : Dig B g) (h0 : 0 < t) : 0 ≤ M g t :=
  mul_nonneg h0.le (add_nonneg (rder_nonneg h h0) (rval_nonneg h h0))

theorem W_le_M (h : Dig B g) (h0 : 0 < t) (h1 : t < 1) : W g t ≤ M g t := by
  rw [M_step h.bdd h0 h1]
  linarith [mul_nonneg h0.le (M_nonneg (h.shift 1) h0)]

/-- The greatest weight `B t / (1 - t)`. -/
def XM (B : ℤ) (t : ℝ) : ℝ := B * t / (1 - t)

theorem W_le (h : Dig B g) (h0 : 0 < t) (h1 : t < 1) : W g t ≤ XM B t := by
  have h2 := hasSum_le (fun n => mul_le_mul_of_nonneg_right
      (show (g n : ℝ) ≤ B by exact_mod_cast (h n).2) (pow_nonneg h0.le n))
    (summable_rval h.bdd h0 h1).hasSum ((hasSum_geometric_of_lt_one h0.le h1).mul_left (B : ℝ))
  have h3 : W g t ≤ t * (B * (1 - t)⁻¹) := mul_le_mul_of_nonneg_left h2 h0.le
  rw [XM, div_eq_mul_inv]
  linarith

theorem B_nonneg (h : Dig B g) : (0 : ℝ) ≤ B := by exact_mod_cast (h 0).1.trans (h 0).2

theorem XM_nonneg (h : Dig B g) (h0 : 0 < t) (h1 : t < 1) : 0 ≤ XM B t :=
  div_nonneg (mul_nonneg (B_nonneg h) h0.le) (by linarith)

theorem M_le (h : Dig B g) (h0 : 0 < t) (h1 : t < 1) : M g t ≤ XM B t / (1 - t) := by
  have s := (summable_rder h.bdd h0 h1).add (summable_rval h.bdd h0 h1)
  have h2 : rder g t + rval g t ≤ B * (1 / (1 - t) ^ 2) := by
    unfold rder rval
    rw [← (summable_rder h.bdd h0 h1).tsum_add (summable_rval h.bdd h0 h1)]
    refine hasSum_le (fun n => ?_) s.hasSum ((hasSum_succ_geom h0 h1).mul_left (B : ℝ))
    have h3 : (g n : ℝ) ≤ B := by exact_mod_cast (h n).2
    have h4 : (0 : ℝ) ≤ ((n : ℝ) + 1) * t ^ n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  have h3 : M g t ≤ t * (B * (1 / (1 - t) ^ 2)) := mul_le_mul_of_nonneg_left h2 h0.le
  have h4 : (1 - t) ≠ 0 := by linarith
  have h5 : XM B t / (1 - t) = t * (B * (1 / (1 - t) ^ 2)) := by
    rw [XM, div_div, ← pow_two]; ring
  rw [h5]; exact h3

/-- Every number of steps gives an upper bound for the moment in terms of the weight. -/
theorem M_le_step (h0 : 0 < t) (h1 : t < 1) (J : ℕ) : ∀ {g : ℕ → ℤ}, Dig B g →
    M g t ≤ J * W g t + t ^ J * (XM B t / (1 - t)) := by
  induction J with
  | zero => intro g h; simpa using M_le h h0 h1
  | succ J ih =>
    intro g h
    have h2 := ih (h.shift 1)
    have h3 := M_step h.bdd h0 h1
    have h4 : t * W (S g 1) t ≤ W g t := by
      rw [W_step h.bdd h0 h1, mul_add]
      have : (0 : ℝ) ≤ g 0 := by exact_mod_cast (h 0).1
      nlinarith [mul_nonneg h0.le this]
    have h5 := mul_le_mul_of_nonneg_left h2 h0.le
    have h6 : (J : ℝ) * (t * W (S g 1) t) ≤ J * W g t :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg J)
    rw [h3, pow_succ]
    push_cast
    nlinarith

/-! ### Tails with bounded remainders -/

/-- All remainders `W (S g k)` are at most `c`. -/
def TailLe (c t : ℝ) (g : ℕ → ℤ) : Prop := ∀ k, W (S g k) t ≤ c

theorem TailLe.shift {c : ℝ} (h : TailLe c t g) (k : ℕ) : TailLe c t (S g k) := fun j => by
  rw [S_S]; exact h _

theorem TailLe.mono {c c' : ℝ} (h : TailLe c t g) (hc : c ≤ c') : TailLe c' t g := fun k => (h k).trans hc

/-- The moment of a tail with remainders at most `c`. -/
theorem M_le_of_tail {c : ℝ} (hg : Dig B g) (h : TailLe c t g) (h0 : 0 < t) (h1 : t < 1) :
    M g t ≤ c / (1 - t) := by
  have h2 : (0 : ℝ) < 1 - t := by linarith
  -- after `n` steps
  have key : ∀ n : ℕ, ∀ {g : ℕ → ℤ}, Dig B g → TailLe c t g →
      M g t ≤ c * ((1 - t ^ n) / (1 - t)) + t ^ n * (XM B t / (1 - t)) := by
    intro n
    induction n with
    | zero => intro g hg _; simpa using M_le hg h0 h1
    | succ n ih =>
      intro g hg h
      have h3 := ih (hg.shift 1) (h.shift 1)
      have h4 := M_step hg.bdd h0 h1
      have h5 : W g t ≤ c := h 0
      have h6 := mul_le_mul_of_nonneg_left h3 h0.le
      have h7 : c * ((1 - t ^ (n + 1)) / (1 - t)) = c + t * (c * ((1 - t ^ n) / (1 - t))) := by
        field_simp; ring
      rw [h4, h7, pow_succ]
      nlinarith
  have h3 : Tendsto (fun n : ℕ => c * ((1 - t ^ n) / (1 - t)) + t ^ n * (XM B t / (1 - t))) atTop
      (𝓝 (c * ((1 - 0) / (1 - t)) + 0 * (XM B t / (1 - t)))) := by
    have h4 := tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1
    exact (((tendsto_const_nhds.sub h4).div_const _).const_mul _).add (h4.mul_const _)
  have h4 := ge_of_tendsto' h3 fun n => key n hg h
  simpa [div_eq_mul_inv] using h4

/-- The same with the first weight kept. -/
theorem M_le_of_tail' {c : ℝ} (hg : Dig B g) (h : TailLe c t (S g 1)) (h0 : 0 < t) (h1 : t < 1) :
    M g t ≤ W g t + t * (c / (1 - t)) := by
  rw [M_step hg.bdd h0 h1]
  linarith [mul_le_mul_of_nonneg_left (M_le_of_tail (hg.shift 1) h h0 h1) h0.le]

/-! ### Dependence on the parameter -/

theorem abs_pow_sub_pow_le {x v τ : ℝ} (hx0 : 0 ≤ x) (hv0 : 0 ≤ v) (hx : x ≤ τ) (hv : v ≤ τ) (n : ℕ) :
    |x ^ (n + 1) - v ^ (n + 1)| ≤ (n + 1) * τ ^ n * |x - v| := by
  have hτ : 0 ≤ τ := hx0.trans hx
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - v ^ (n + 1 + 1) = x * (x ^ (n + 1) - v ^ (n + 1)) + v ^ (n + 1) * (x - v) := by
      ring
    have h1 : |x * (x ^ (n + 1) - v ^ (n + 1))| ≤ τ * ((n + 1) * τ ^ n * |x - v|) := by
      rw [abs_mul, abs_of_nonneg hx0]
      exact mul_le_mul hx ih (abs_nonneg _) hτ
    have h2 : |v ^ (n + 1) * (x - v)| ≤ τ ^ (n + 1) * |x - v| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hv0 _)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv0 hv _) (abs_nonneg _)
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast; ring

theorem W_eq_tsum (g : ℕ → ℤ) (t : ℝ) : W g t = ∑' n : ℕ, (g n : ℝ) * t ^ (n + 1) := by
  rw [W, rval, ← tsum_mul_left]
  exact tsum_congr fun n => by ring

theorem summable_W (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) :
    Summable fun n : ℕ => (g n : ℝ) * t ^ (n + 1) := by
  refine ((summable_rval h h0 h1).mul_left t).congr fun n => ?_
  ring

theorem M_eq_tsum (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) :
    M g t = ∑' n : ℕ, ((n : ℝ) + 1) * (g n : ℝ) * t ^ (n + 1) := by
  unfold M rder rval
  rw [← (summable_rder h h0 h1).tsum_add (summable_rval h h0 h1), ← tsum_mul_left]
  exact tsum_congr fun n => by ring

theorem summable_M (h : Bdd B g) (h0 : 0 < t) (h1 : t < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) * (g n : ℝ) * t ^ (n + 1) := by
  refine (((summable_rder h h0 h1).add (summable_rval h h0 h1)).mul_left t).congr fun n => ?_
  ring

theorem W_lip (h : Bdd B g) {x v τ : ℝ} (hx0 : 0 < x) (hv0 : 0 < v) (hx : x ≤ τ) (hv : v ≤ τ)
    (hτ : τ < 1) : |W g x - W g v| ≤ B / (1 - τ) ^ 2 * |x - v| := by
  have hτ0 : 0 < τ := hx0.trans_le hx
  have hB : (0 : ℝ) ≤ B := (abs_nonneg _).trans (abs_coeff_le h 0)
  rw [W_eq_tsum, W_eq_tsum, ← (summable_W h hx0 (hx.trans_lt hτ)).tsum_sub
    (summable_W h hv0 (hv.trans_lt hτ))]
  have hs := ((hasSum_succ_geom hτ0 hτ).mul_left (B : ℝ)).mul_right |x - v|
  have e : B / (1 - τ) ^ 2 * |x - v| = B * (1 / (1 - τ) ^ 2) * |x - v| := by ring
  rw [e, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  calc |(g n : ℝ)| * |x ^ (n + 1) - v ^ (n + 1)| ≤ B * ((n + 1) * τ ^ n * |x - v|) :=
        mul_le_mul (abs_coeff_le h n) (abs_pow_sub_pow_le hx0.le hv0.le hx hv n) (abs_nonneg _) hB
    _ = _ := by ring

/-- `∑ (n+1)(n+2) τⁿ = 2/(1-τ)³`. -/
theorem hasSum_two {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * (n + 2) * τ ^ n) (2 / (1 - τ) ^ 3) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := τ)
    (by rwa [Real.norm_of_nonneg h0.le])).mul_left 2
  convert h using 1
  · funext n
    have : ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * (n + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    rw [this]; ring
  · ring

theorem M_lip (h : Bdd B g) {x v τ : ℝ} (hx0 : 0 < x) (hv0 : 0 < v) (hx : x ≤ τ) (hv : v ≤ τ)
    (hτ : τ < 1) : |M g x - M g v| ≤ 2 * B / (1 - τ) ^ 3 * |x - v| := by
  have hτ0 : 0 < τ := hx0.trans_le hx
  have hB : (0 : ℝ) ≤ B := (abs_nonneg _).trans (abs_coeff_le h 0)
  have hx1 := hx.trans_lt hτ
  have hv1 := hv.trans_lt hτ
  rw [M_eq_tsum h hx0 hx1, M_eq_tsum h hv0 hv1, ← (summable_M h hx0 hx1).tsum_sub (summable_M h hv0 hv1)]
  have hs := ((hasSum_two hτ0 hτ).mul_left (B : ℝ)).mul_right |x - v|
  have e : 2 * B / (1 - τ) ^ 3 * |x - v| = B * (2 / (1 - τ) ^ 3) * |x - v| := by ring
  rw [e, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hs fun n => ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hn]
  have h2 := abs_pow_sub_pow_le hx0.le hv0.le hx hv n
  have h3 : (0 : ℝ) ≤ τ ^ n * |x - v| := by positivity
  calc ((n : ℝ) + 1) * |(g n : ℝ)| * |x ^ (n + 1) - v ^ (n + 1)|
      ≤ ((n : ℝ) + 1) * B * ((n + 1) * τ ^ n * |x - v|) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (abs_coeff_le h n) hn) h2 (abs_nonneg _) (by positivity)
    _ ≤ B * ((n + 1) * (n + 2) * τ ^ n) * |x - v| := by
        have : ((n : ℝ) + 1) * (n + 1) ≤ (n + 1) * (n + 2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hB h3)]

end

end Pronic.Gaps
