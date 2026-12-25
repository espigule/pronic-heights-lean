import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# A live square-adjacent witness at every height next to `q²`, `q ≥ 8`

This file proves Proposition 6.7 of the paper. For `q ≥ 8`, `k ∈ {0, 1, 2}` and
`h = q² - 2 + k`, `m = q² - 2q + k`, `W = h - m = 2q - 2`, there is a series
`F = 1 - 2qz + ∑_{j ≥ 2} a_j z^j` with integer digits `m ≤ a_j ≤ h` that has a double zero
`t ∈ (1/(q+1), 1/q)`, and at every level from the second digit on one digit can be changed by one
while the later ones compensate: the level is ascending or descending with margin `1/(2q)`.

The proof is that of the paper. For a prefix `σ` with offsets `g_i = a_i - m` we follow the function
`Y(β) = β U_σ(β)`; appending the offset `g` replaces `Y` by `β (Y - g)`. The location of its
maximum is read off from `β Y' - n Y`, which obeys a one-step recursion (`Reach.deriv_bounds`).
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Set Filter Topology

namespace Pronic.Live

noncomputable section

/-- `β U(β)` for the empty tail `(1, -2q)`. -/
def V (q m b : ℝ) : ℝ := b * (2 * q - b) - m * b / (b - 1)

/-- The functions `β U_σ(β)` for the prefixes `σ` with `n` offsets in `[0, W]`. -/
inductive Reach (q m W : ℝ) : ℕ → (ℝ → ℝ) → Prop
  | zero : Reach q m W 0 (V q m)
  | succ {n : ℕ} {Y : ℝ → ℝ} (g : ℤ) : Reach q m W n Y → (0 : ℝ) ≤ g → (g : ℝ) ≤ W →
      Reach q m W (n + 1) (fun b => b * (Y b - g))

variable {q m W : ℝ}

theorem hasDerivAt_V {b : ℝ} (hb : 1 < b) :
    HasDerivAt (V q m) (2 * q - 2 * b + m / (b - 1) ^ 2) b := by
  have h1 : b - 1 ≠ 0 := by linarith
  have h2 : HasDerivAt (fun b : ℝ => b * (2 * q - b)) (1 * (2 * q - b) + b * (-1)) b :=
    (hasDerivAt_id b).mul ((hasDerivAt_id b).const_sub (2 * q))
  have h3 : HasDerivAt (fun b : ℝ => m * b / (b - 1))
      ((m * 1 * (b - 1) - m * b * 1) / (b - 1) ^ 2) b :=
    ((hasDerivAt_id b).const_mul m).div ((hasDerivAt_id b).sub_const 1) h1
  refine (h2.sub h3).congr_deriv ?_
  field_simp
  ring

/-- Derivative and the two bounds for `β Y' - n Y`. -/
theorem Reach.deriv_bounds {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) {b : ℝ} (hb : 1 < b) :
    ∃ D, HasDerivAt Y D b ∧
      b ^ (n + 1) * (2 * q - 2 * b + m / (b - 1) ^ 2) ≤ b * D - n * Y b ∧
      b * D - n * Y b ≤ b ^ (n + 1) * (2 * q - 2 * b + (m + W) / (b - 1) ^ 2)
        - W * b * (n / (b - 1) + 1 / (b - 1) ^ 2) := by
  have hb0 : 0 < b := by linarith
  have h1 : b - 1 ≠ 0 := by linarith
  induction hY with
  | zero =>
    refine ⟨_, hasDerivAt_V hb, ?_, ?_⟩
    · simp
    · apply le_of_eq
      field_simp
      ring
  | @succ n Y g _ hg0 hgW ih =>
    obtain ⟨D, hD, hlo, hhi⟩ := ih
    refine ⟨1 * (Y b - g) + b * D, (hasDerivAt_id b).mul (hD.sub_const (g : ℝ)), ?_, ?_⟩
    · have hn : (0 : ℝ) ≤ n * g := by positivity
      have e : b * (1 * (Y b - g) + b * D) - ((n + 1 : ℕ) : ℝ) * (b * (Y b - g))
          = b * ((b * D - n * Y b) + n * g) := by push_cast; ring
      rw [e, pow_succ']
      nlinarith [mul_le_mul_of_nonneg_left hlo hb0.le, mul_nonneg hb0.le hn]
    · have hn : (n : ℝ) * g ≤ n * W := by gcongr
      have e : b * (1 * (Y b - g) + b * D) - ((n + 1 : ℕ) : ℝ) * (b * (Y b - g))
          = b * ((b * D - n * Y b) + n * g) := by push_cast; ring
      have e2 : b ^ (n + 1 + 1) * (2 * q - 2 * b + (m + W) / (b - 1) ^ 2)
            - W * b * (((n + 1 : ℕ) : ℝ) / (b - 1) + 1 / (b - 1) ^ 2)
          = b * ((b ^ (n + 1) * (2 * q - 2 * b + (m + W) / (b - 1) ^ 2)
            - W * b * (n / (b - 1) + 1 / (b - 1) ^ 2)) + n * W) := by
        push_cast
        field_simp
        ring
      rw [e, e2]
      exact mul_le_mul_of_nonneg_left (add_le_add hhi hn) hb0.le

theorem Reach.continuousOn {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) : ContinuousOn Y (Ioi 1) :=
  fun _ hb => let ⟨_, hD, _⟩ := hY.deriv_bounds hb; hD.continuousAt.continuousWithinAt

theorem Reach.le_V {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) {b : ℝ} (hb : 1 < b) :
    Y b ≤ b ^ n * V q m b := by
  have hb0 : 0 < b := by linarith
  induction hY with
  | zero => simp
  | @succ n Y g _ hg0 _ ih =>
    have : b * (Y b - g) ≤ b * (b ^ n * V q m b) := by gcongr; linarith
    calc b * (Y b - g) ≤ b * (b ^ n * V q m b) := this
      _ = b ^ (n + 1) * V q m b := by ring

/-- Where `Y` is positive, `β` lies in a fixed compact interval. -/
theorem Reach.mem_of_pos {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) (hq : 0 < q) (hm : 0 < m)
    {b : ℝ} (hb : 1 < b) (hp : 0 < Y b) : b ∈ Icc (1 + m / (2 * q)) (2 * q) := by
  have hb0 : 0 < b := by linarith
  have h1 : 0 < b - 1 := by linarith
  have hV : 0 < V q m b := by
    have := lt_of_lt_of_le hp (hY.le_V hb)
    exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  have e : V q m b = b / (b - 1) * ((2 * q - b) * (b - 1) - m) := by
    unfold V; field_simp <;> ring
  rw [e] at hV
  have h2 : 0 < (2 * q - b) * (b - 1) - m := (pos_iff_pos_of_mul_pos hV).1 (by positivity)
  have h3 : 0 < 2 * q - b := by
    by_contra hcon
    have : (2 * q - b) * (b - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) h1.le
    linarith
  constructor
  · have : m / (2 * q) ≤ b - 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · linarith

/-- A function that is continuous on `(1, ∞)` and positive only on a compact part has a maximum. -/
theorem exists_max {Z : ℝ → ℝ} (hc : ContinuousOn Z (Ioi 1)) {A B : ℝ} (hA : 1 < A)
    (hpos : ∀ b, 1 < b → 0 < Z b → b ∈ Icc A B) {c : ℝ} (hc1 : 1 < c) (hcp : 0 < Z c) :
    ∃ b, 1 < b ∧ 0 < Z b ∧ ∀ b', 1 < b' → Z b' ≤ Z b := by
  have hsub : Icc A B ⊆ Ioi 1 := fun x hx => lt_of_lt_of_le hA hx.1
  obtain ⟨b, hbK, hb⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hpos c hc1 hcp⟩ (hc.mono hsub)
  have h0 : 0 < Z b := lt_of_lt_of_le hcp (hb (hpos c hc1 hcp))
  refine ⟨b, hsub hbK, h0, fun b' hb' => ?_⟩
  rcases le_or_gt (Z b') 0 with h | h
  · linarith
  · exact hb (hpos b' hb' h)

theorem deriv_zero_of_max {Z : ℝ → ℝ} {b D : ℝ} (hb : 1 < b) (hmax : ∀ b', 1 < b' → Z b' ≤ Z b)
    (hD : HasDerivAt Z D b) : D = 0 := by
  have : IsLocalMax Z b := by
    filter_upwards [Ioi_mem_nhds hb] with x hx using hmax x hx
  exact this.hasDerivAt_eq_zero hD

/-- If `V' ≤ 0` at `b`, then `b` lies to the right of `q + d`. -/
theorem loc_lower {d b : ℝ} (hd : 0 ≤ d) (hm0 : 0 < m)
    (hm : 2 * d * (q + d - 1) ^ 2 < m) (hb : 1 < b)
    (h : 2 * q - 2 * b + m / (b - 1) ^ 2 ≤ 0) : q + d < b := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 0 < b - 1 := by linarith
  have h2 : m ≤ 2 * (b - q) * (b - 1) ^ 2 := by
    have : m / (b - 1) ^ 2 ≤ 2 * (b - q) := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  rcases le_or_gt b q with hbq | hbq
  · have : 2 * (b - q) * (b - 1) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · have h3 : 2 * (b - q) * (b - 1) ^ 2 ≤ 2 * d * (q + d - 1) ^ 2 := by
      have : (b - 1) ^ 2 ≤ (q + d - 1) ^ 2 := by gcongr
      have : 2 * (b - q) ≤ 2 * d := by linarith
      gcongr
    linarith

/-- If `2q - 2b + h/(b-1)² ≥ 0`, then `b` lies to the left of `q + d`. -/
theorem loc_upper {h d b : ℝ} (hd : 0 ≤ d) (hqd : 1 < q + d)
    (hh : h < 2 * d * (q + d - 1) ^ 2) (hb : 1 < b)
    (h0 : 0 ≤ 2 * q - 2 * b + h / (b - 1) ^ 2) : b < q + d := by
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : 0 < b - 1 := by linarith
  have h2 : 2 * (b - q) * (b - 1) ^ 2 ≤ h := by
    have : 2 * (b - q) ≤ h / (b - 1) ^ 2 := by linarith
    rwa [le_div_iff₀ (by positivity)] at this
  have h3 : 2 * d * (q + d - 1) ^ 2 ≤ 2 * (b - q) * (b - 1) ^ 2 := by
    have h4 : (q + d - 1) ^ 2 ≤ (b - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h5 : 2 * d ≤ 2 * (b - q) := by linarith
    exact mul_le_mul h5 h4 (sq_nonneg _) (by linarith)
  linarith

/-- The standing hypotheses: `q ≥ 8`, `W = 2q - 2` and `q² - 2q ≤ m ≤ q² - 2q + 2`, so that
`h = m + W` is one of the three heights next to `q²`. -/
structure Hyp (q m W : ℝ) : Prop where
  hq : 8 ≤ q
  hW : W = 2 * q - 2
  hm1 : q ^ 2 - 2 * q ≤ m
  hm2 : m ≤ q ^ 2 - 2 * q + 2

theorem Hyp.m_pos (H : Hyp q m W) : 0 < m := by nlinarith [H.hq, H.hm1]

/-- A prefix is viable if its lowest completion takes negative values on `(0,1)` and its largest
completion does not. -/
def Viable (W : ℝ) (Y : ℝ → ℝ) : Prop :=
  (∃ c, 1 < c ∧ 0 < Y c) ∧ ∀ c, 1 < c → Y c ≤ W * c / (c - 1)

/-- `b` is a point where `Y` attains a positive maximum over `(1, ∞)`. -/
def MaxAt (Y : ℝ → ℝ) (b : ℝ) : Prop := 1 < b ∧ 0 < Y b ∧ ∀ c, 1 < c → Y c ≤ Y b

theorem compact_lower (H : Hyp q m W) : 1 < 1 + m / (2 * q) := by
  have := H.m_pos
  have := H.hq
  have : 0 < m / (2 * q) := by positivity
  linarith

theorem Reach.exists_maxAt {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) (H : Hyp q m W)
    (hv : Viable W Y) : ∃ b, MaxAt Y b := by
  obtain ⟨c, hc, hcp⟩ := hv.1
  have hq := H.hq
  obtain ⟨b, h1, h2, h3⟩ := exists_max hY.continuousOn (compact_lower H)
    (fun b hb hp => hY.mem_of_pos (by linarith) H.m_pos hb hp) hc hcp
  exact ⟨b, h1, h2, h3⟩

/-- Lemma 6.5(i): the maximum point lies to the right of `q + d`, for every `d` with
`φ(q + d) < m`. -/
theorem Reach.max_gt {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) (H : Hyp q m W) {b d : ℝ}
    (hb : MaxAt Y b) (hd : 0 ≤ d) (hdm : 2 * d * (q + d - 1) ^ 2 < m) : q + d < b := by
  obtain ⟨hb1, hbp, hmax⟩ := hb
  obtain ⟨D, hD, hlo, -⟩ := hY.deriv_bounds hb1
  have hD0 := deriv_zero_of_max hb1 hmax hD
  have hq := H.hq
  have hb0 : 0 < b := by linarith
  refine loc_lower hd H.m_pos hdm hb1 ?_
  have h1 : b ^ (n + 1) * (2 * q - 2 * b + m / (b - 1) ^ 2) ≤ 0 := by
    have : 0 ≤ (n : ℝ) * Y b := by positivity
    rw [hD0] at hlo
    linarith
  exact nonpos_of_mul_nonpos_right h1 (by positivity)

/-- `φ(q + 2/5) < m` and `φ(q + 3/5) > h` for `q ≥ 8`. -/
theorem Hyp.phi_low (H : Hyp q m W) : 2 * (2 / 5 : ℝ) * (q + 2 / 5 - 1) ^ 2 < m := by
  nlinarith [H.hq, H.hm1]

theorem Hyp.phi_high (H : Hyp q m W) : m + W < 2 * (3 / 5 : ℝ) * (q + 3 / 5 - 1) ^ 2 := by
  nlinarith [H.hq, H.hm2, H.hW]

theorem Hyp.W_pos (H : Hyp q m W) : 0 < W := by linarith [H.hq, H.hW]

/-- Lemma 6.5(i): the maximum point of a viable prefix lies to the left of `q + 3/5`. -/
theorem Reach.max_lt {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) (H : Hyp q m W) {b : ℝ}
    (hv : Viable W Y) (hb : MaxAt Y b) : b < q + 3 / 5 := by
  obtain ⟨hb1, hbp, hmax⟩ := hb
  obtain ⟨D, hD, -, hhi⟩ := hY.deriv_bounds hb1
  have hD0 := deriv_zero_of_max hb1 hmax hD
  have hq := H.hq
  have hW := H.W_pos
  have hb0 : 0 < b := by linarith
  have h1 : 0 < b - 1 := by linarith
  refine loc_upper (by norm_num) (by linarith) H.phi_high hb1 ?_
  have h2 : (n : ℝ) * Y b ≤ n * (W * b / (b - 1)) := by
    have := hv.2 b hb1
    gcongr
  have e : W * b * (n / (b - 1) + 1 / (b - 1) ^ 2) =
      n * (W * b / (b - 1)) + W * b / (b - 1) ^ 2 := by field_simp <;> ring
  have h3 : 0 ≤ W * b / (b - 1) ^ 2 := by positivity
  have h4 : 0 ≤ b ^ (n + 1) * (2 * q - 2 * b + (m + W) / (b - 1) ^ 2) := by
    rw [hD0, e] at hhi
    linarith
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

/-- Appending an offset. -/
def child (Y : ℝ → ℝ) (g : ℤ) : ℝ → ℝ := fun b => b * (Y b - g)

/-- Lemma 6.5(ii), viability: an integer `g ∈ [0, W]` just below the maximum gives a viable
continuation. -/
theorem Reach.child_viable {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) (H : Hyp q m W) {b : ℝ}
    (hv : Viable W Y) (hb : MaxAt Y b) {g : ℤ} (hg0 : (0 : ℝ) ≤ g) (hg1 : (g : ℝ) < Y b)
    (hg2 : Y b - g ≤ W / (q - 2 / 5)) : Viable W (child Y g) := by
  obtain ⟨hb1, hbp, hmax⟩ := hb
  have hq := H.hq
  have hW := H.W_pos
  refine ⟨⟨b, hb1, mul_pos (by linarith) (by linarith)⟩, fun c hc => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  -- `Z β = Y β - W/(β-1)` exceeds `g` at `c`, hence has a positive maximum `y > g`
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun x => Y x - W / (x - 1) := ⟨_, rfl⟩
  have hZle : ∀ x, 1 < x → Z x ≤ Y x := fun x hx => by
    have : 0 ≤ W / (x - 1) := div_nonneg hW.le (by linarith)
    simp only [hZ]; linarith
  have hcg : (g : ℝ) < Z c := by
    have h1 : 0 < c - 1 := by linarith
    have h0 : 0 < c := by linarith
    have h2 : W * c / (c - 1) = c * (W / (c - 1)) := by ring
    have h3 : c * (W / (c - 1)) < c * (Y c - g) := by rw [← h2]; exact hcon
    have := lt_of_mul_lt_mul_left h3 h0.le
    simp only [hZ]; linarith
  have hZc : ContinuousOn Z (Ioi 1) := by
    have hinv : ContinuousOn (fun x : ℝ => W / (x - 1)) (Ioi 1) := by
      intro x hx
      have hx1 : x - 1 ≠ 0 := (sub_pos.2 hx).ne'
      have h1 : ContinuousAt (fun x : ℝ => x - 1) x := by fun_prop
      exact (continuousAt_const.div h1 hx1).continuousWithinAt
    rw [hZ]
    exact hY.continuousOn.sub hinv
  obtain ⟨w, hw1, hwp, hwmax⟩ := exists_max hZc (compact_lower H)
    (fun x hx hp => hY.mem_of_pos (by linarith) H.m_pos hx (lt_of_lt_of_le hp (hZle x hx)))
    hc (lt_of_le_of_lt hg0 hcg)
  have hw0 : 0 < w := by linarith
  have hw2 : 0 < w - 1 := by linarith
  have hyg : (g : ℝ) < Z w := lt_of_lt_of_le hcg (hwmax c hc)
  -- `y ≤ W` by viability
  have hyW : Z w ≤ W := by
    have h1 := hv.2 w hw1
    have h2 : W * w / (w - 1) - W / (w - 1) = W := by field_simp <;> ring
    simp only [hZ]; linarith
  -- the derivative vanishes at `w`
  obtain ⟨D, hD, -, hhi⟩ := hY.deriv_bounds hw1
  have hDW : HasDerivAt (fun x : ℝ => W / (x - 1)) (-W / (w - 1) ^ 2) w :=
    ((hasDerivAt_const w W).div ((hasDerivAt_id w).sub_const 1) hw2.ne').congr_deriv (by simp)
  have hD0 : D - -W / (w - 1) ^ 2 = 0 :=
    deriv_zero_of_max hw1 hwmax (by rw [hZ]; exact hD.sub hDW)
  have hDe : D = -W / (w - 1) ^ 2 := by linarith
  have hYe : Y w = Z w + W / (w - 1) := by simp only [hZ]; ring
  have hloc : w < q + 3 / 5 := by
    refine loc_upper (by norm_num) (by linarith) H.phi_high hw1 ?_
    have e : w ^ (n + 1) * (2 * q - 2 * w + (m + W) / (w - 1) ^ 2)
        - W * w * (n / (w - 1) + 1 / (w - 1) ^ 2) - (w * D - n * Y w)
        = w ^ (n + 1) * (2 * q - 2 * w + (m + W) / (w - 1) ^ 2) - n * (W - Z w) := by
      rw [hDe, hYe]
      field_simp
      ring
    have h5 : 0 ≤ (n : ℝ) * (W - Z w) := mul_nonneg (by positivity) (by linarith)
    have h6 : 0 ≤ w ^ (n + 1) * (2 * q - 2 * w + (m + W) / (w - 1) ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right h6 (by positivity)
  -- so `y ≤ x - W/(q - 2/5) ≤ g`, a contradiction
  have h7 : W / (q - 2 / 5) ≤ W / (w - 1) := by
    apply div_le_div_of_nonneg_left hW.le hw2; linarith
  have h8 := hmax w hw1
  linarith

/-- Both maximum points lie in `(q + 2/5, q + 3/5)`. -/
theorem Reach.max_mem {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) (H : Hyp q m W) {b : ℝ}
    (hv : Viable W Y) (hb : MaxAt Y b) : q + 2 / 5 < b ∧ b < q + 3 / 5 :=
  ⟨hY.max_gt H hb (by norm_num) H.phi_low, hY.max_lt H hv hb⟩

/-- Lemma 6.5(ii), the bounds for the new maximum. -/
theorem child_max_bounds {Y : ℝ → ℝ} (H : Hyp q m W) {b b' : ℝ} (hb : MaxAt Y b)
    (hI : q + 2 / 5 < b ∧ b < q + 3 / 5) {g : ℤ} (hg1 : (g : ℝ) < Y b)
    (hb' : MaxAt (child Y g) b') (hI' : q + 2 / 5 < b' ∧ b' < q + 3 / 5) :
    (q + 2 / 5) * (Y b - g) ≤ child Y g b' ∧ child Y g b' ≤ (q + 3 / 5) * (Y b - g) := by
  have hs : 0 < Y b - g := by linarith
  have hq := H.hq
  constructor
  · calc (q + 2 / 5) * (Y b - g) ≤ b * (Y b - g) := by gcongr; exact hI.1.le
      _ = child Y g b := rfl
      _ ≤ child Y g b' := hb'.2.2 b hb.1
  · have h1 : Y b' - g ≤ Y b - g := by linarith [hb.2.2 b' hb'.1]
    calc child Y g b' = b' * (Y b' - g) := rfl
      _ ≤ b' * (Y b - g) := by gcongr; linarith
      _ ≤ (q + 3 / 5) * (Y b - g) := by gcongr; exact hI'.2.le

/-- Lemma 6.5(iii): the maxima of two neighbouring continuations differ by about `q + 1/2`. -/
theorem child_diff {Y : ℝ → ℝ} {b₁ b₂ : ℝ} {g : ℤ} (h₁ : MaxAt (child Y g) b₁)
    (h₂ : MaxAt (child Y (g - 1)) b₂) (hI₁ : q + 2 / 5 < b₁ ∧ b₁ < q + 3 / 5)
    (hI₂ : q + 2 / 5 < b₂ ∧ b₂ < q + 3 / 5) :
    q + 2 / 5 < child Y (g - 1) b₂ - child Y g b₁ ∧
      child Y (g - 1) b₂ - child Y g b₁ < q + 3 / 5 := by
  have e : ∀ c, child Y (g - 1) c = child Y g c + c := fun c => by
    simp only [child]; push_cast; ring
  constructor
  · have := h₂.2.2 b₁ h₁.1
    rw [e b₁] at this
    linarith [hI₁.1]
  · have := h₁.2.2 b₂ h₂.1
    rw [e b₂]
    linarith [hI₂.2]

/-- The width of the window: two neighbouring offsets are both viable. -/
theorem Hyp.width (H : Hyp q m W) : 2 - 11 / 5 * (1 / q) ≤ W / (q - 2 / 5) := by
  have hq := H.hq
  have h1 : 0 < q - 2 / 5 := by linarith
  rw [le_div_iff₀ h1, H.hW]
  have h2 : 0 < 1 / q := by positivity
  have h3 : 1 / q * q = 1 := by field_simp
  have h4 : 1 / q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hq
  nlinarith

/-- A good prefix: `x_σ = N + f` with `1 ≤ N ≤ W` and `1/q ≤ f ≤ 1 - 11/(5q)`. -/
def Good (q W : ℝ) (Y : ℝ → ℝ) : Prop :=
  Viable W Y ∧ ∃ b, MaxAt Y b ∧ ∃ N : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ W ∧
    1 / q ≤ Y b - N ∧ Y b - N ≤ 1 - 11 / 5 * (1 / q)

/-- Two points of the circle at distance more than `2/5` do not both lie in an arc of length
`16/(5q) ≤ 2/5`: the number-theoretic heart of the argument. -/
theorem window {q x x' : ℝ} {Q : ℤ} (hQ : (Q : ℝ) = q) (hq : 8 ≤ q) (h1 : 1 < x)
    (h2 : x' < 2 * q - 1) (h3 : q + 2 / 5 < x' - x) (h4 : x' - x < q + 3 / 5) :
    (∃ N : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 2 * q - 2 ∧ 1 / q ≤ x - N ∧ x - N ≤ 1 - 11 / 5 * (1 / q)) ∨
    (∃ N : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ 2 * q - 2 ∧ 1 / q ≤ x' - N ∧ x' - N ≤ 1 - 11 / 5 * (1 / q)) := by
  have hr0 : 0 < 1 / q := by positivity
  have hr : 1 / q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hq
  set r := 1 / q with hrdef
  have hf1 := Int.floor_le x
  have hf2 := Int.lt_floor_add_one x
  have hN1 : 1 ≤ ⌊x⌋ := Int.le_floor.2 (by push_cast; linarith)
  have hN1' : (1 : ℝ) ≤ ⌊x⌋ := by exact_mod_cast hN1
  have hQ8 : 8 ≤ Q := by have : (8 : ℝ) ≤ Q := by rw [hQ]; exact hq
                         exact_mod_cast this
  have key : ∀ M : ℤ, (M : ℝ) < 2 * q - 1 → (M : ℝ) ≤ 2 * q - 2 := fun M hM => by
    rw [← hQ] at hM ⊢
    have : M < 2 * Q - 1 := by exact_mod_cast hM
    have : M ≤ 2 * Q - 2 := by omega
    exact_mod_cast this
  rcases lt_or_ge (x - ⌊x⌋) r with hlow | hlow
  · right
    refine ⟨⌊x⌋ + Q, by omega, key _ ?_, ?_, ?_⟩ <;> push_cast <;> rw [hQ] <;> linarith
  · rcases le_or_gt (x - ⌊x⌋) (1 - 11 / 5 * r) with hhigh | hhigh
    · left
      exact ⟨⌊x⌋, hN1, key _ (by linarith), hlow, hhigh⟩
    · right
      refine ⟨⌊x⌋ + Q + 1, by omega, key _ ?_, ?_, ?_⟩ <;> push_cast <;> rw [hQ] <;> linarith

/-- Every good prefix has a good continuation, by one of the two neighbouring offsets `N`,
`N - 1`. -/
theorem Reach.good_step {n : ℕ} {Y : ℝ → ℝ} (hY : Reach q m W n Y) (H : Hyp q m W) {Q : ℤ}
    (hQ : (Q : ℝ) = q) {b : ℝ} {N : ℤ} (hv : Viable W Y) (hb : MaxAt Y b) (hN1 : 1 ≤ N)
    (hN2 : (N : ℝ) ≤ W) (hf1 : 1 / q ≤ Y b - N) (hf2 : Y b - N ≤ 1 - 11 / 5 * (1 / q)) :
    ∃ g : ℤ, (g = N ∨ g = N - 1) ∧ (0 : ℝ) ≤ g ∧ (g : ℝ) ≤ W ∧ Good q W (child Y g) := by
  have hq := H.hq
  have hr0 : 0 < 1 / q := by positivity
  have hw := H.width
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hI := hY.max_mem H hv hb
  have hc : ((N - 1 : ℤ) : ℝ) = N - 1 := by push_cast; ring
  have hvA : Viable W (child Y N) :=
    hY.child_viable H hv hb (by linarith) (by linarith) (by linarith)
  have hvB : Viable W (child Y (N - 1)) :=
    hY.child_viable H hv hb (by rw [hc]; linarith) (by rw [hc]; linarith) (by rw [hc]; linarith)
  have hRA : Reach q m W (n + 1) (child Y N) := hY.succ N (by linarith) hN2
  have hRB : Reach q m W (n + 1) (child Y (N - 1)) :=
    hY.succ (N - 1) (by rw [hc]; linarith) (by rw [hc]; linarith)
  obtain ⟨a, ha⟩ := hRA.exists_maxAt H hvA
  obtain ⟨a', ha'⟩ := hRB.exists_maxAt H hvB
  have hIa := hRA.max_mem H hvA ha
  have hIa' := hRB.max_mem H hvB ha'
  have h1 := (child_max_bounds H hb hI (by linarith) ha hIa).1
  have h2 := (child_max_bounds H hb hI (by rw [hc]; linarith) ha' hIa').2
  have h3 := child_diff ha ha' hIa hIa'
  have hx : 1 < child Y N a := by
    have e : q * (1 / q) = 1 := by field_simp
    nlinarith
  have hx' : child Y (N - 1) a' < 2 * q - 1 := by
    have e : q * (1 / q) = 1 := by field_simp
    rw [hc] at h2
    nlinarith
  rcases window hQ hq hx hx' h3.1 h3.2 with ⟨M, hM1, hM2, hM3, hM4⟩ | ⟨M, hM1, hM2, hM3, hM4⟩
  · exact ⟨N, Or.inl rfl, by linarith, hN2, hvA, a, ha, M, hM1, by rw [H.hW]; exact hM2, hM3, hM4⟩
  · exact ⟨N - 1, Or.inr rfl, by rw [hc]; linarith, by rw [hc]; linarith, hvB, a', ha', M, hM1,
      by rw [H.hW]; exact hM2, hM3, hM4⟩

/-! ### The start of the path -/

theorem V_half {q : ℝ} (hq : 8 ≤ q) (k : ℝ) :
    V q (q ^ 2 - 2 * q + k) (q + 1 / 2) = q + 1 - k + 1 / 4 + (3 - 4 * k) / (4 * q - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = (d + 1) / 2 := ⟨2 * q - 1, by ring⟩
  have hd : d ≠ 0 := by linarith
  have e1 : (d + 1) / 2 + 1 / 2 - 1 = d / 2 := by ring
  have e2 : 4 * ((d + 1) / 2) - 2 = 2 * d := by ring
  unfold V
  rw [e1, e2]
  field_simp
  ring

/-- `V` lies below its tangent at `q + 1/2`. -/
theorem V_le_tangent (hm : 0 ≤ m) {b c : ℝ} (hb : 1 < b) (hc : 1 < c) :
    V q m c ≤ V q m b + (2 * q - 2 * b + m / (b - 1) ^ 2) * (c - b) := by
  have h1 : 0 < b - 1 := by linarith
  have h2 : 0 < c - 1 := by linarith
  have e : V q m b + (2 * q - 2 * b + m / (b - 1) ^ 2) * (c - b) - V q m c
      = (c - b) ^ 2 * (1 + m / ((c - 1) * (b - 1) ^ 2)) := by
    unfold V
    field_simp
    ring
  have : 0 ≤ (c - b) ^ 2 * (1 + m / ((c - 1) * (b - 1) ^ 2)) := by positivity
  linarith

/-- The empty tail is viable. -/
theorem viable_root (H : Hyp q m W) (hpos : 0 < V q m (q + 1 / 2)) : Viable W (V q m) := by
  have hq := H.hq
  refine ⟨⟨q + 1 / 2, by linarith, hpos⟩, fun c hc => ?_⟩
  have h1 : 0 < c - 1 := by linarith
  have h2 : (2 * q - c) * (c - 1) ≤ m + W := by
    nlinarith [sq_nonneg (c - q - 1 / 2), H.hm1, H.hW]
  have e : W * c / (c - 1) - V q m c = c * (m + W - (2 * q - c) * (c - 1)) / (c - 1) := by
    unfold V
    field_simp
    ring
  have : 0 ≤ c * (m + W - (2 * q - c) * (c - 1)) / (c - 1) := by
    apply div_nonneg _ h1.le
    apply mul_nonneg (by linarith) (by linarith)
  linarith

/-- The maximum of `V` lies within `3/200` of its value at `q + 1/2`. -/
theorem root_bounds (H : Hyp q m W) {b : ℝ} (hv : Viable W (V q m)) (hb : MaxAt (V q m) b) :
    V q m (q + 1 / 2) ≤ V q m b ∧ V q m b ≤ V q m (q + 1 / 2) + 3 / 200 := by
  have hq := H.hq
  have hm := H.m_pos
  refine ⟨hb.2.2 _ (by linarith), ?_⟩
  have hI := (Reach.zero (q := q) (m := m) (W := W)).max_mem H hv hb
  have h1 := V_le_tangent (q := q) hm.le (b := q + 1 / 2) (c := b) (by linarith) hb.1
  obtain ⟨s, hs⟩ : ∃ s, s = 2 * q - 2 * (q + 1 / 2) + m / (q + 1 / 2 - 1) ^ 2 := ⟨_, rfl⟩
  rw [← hs] at h1
  have hd : 0 < (q + 1 / 2 - 1) ^ 2 := by
    have : 0 < q + 1 / 2 - 1 := by linarith
    positivity
  have hs1 : -(3 / 20) ≤ s := by
    have : 17 / 20 ≤ m / (q + 1 / 2 - 1) ^ 2 := by
      rw [le_div_iff₀ hd]
      nlinarith [H.hm1]
    rw [hs]; linarith
  have hs2 : s ≤ 0 := by
    have : m / (q + 1 / 2 - 1) ^ 2 ≤ 1 := by
      rw [div_le_one hd]
      nlinarith [H.hm2]
    rw [hs]; linarith
  have h2 : s * (b - (q + 1 / 2)) ≤ 3 / 200 := by
    have : 0 ≤ -s * (1 / 10 + (b - (q + 1 / 2))) :=
      mul_nonneg (by linarith) (by linarith [hI.1])
    linarith
  linarith

set_option maxHeartbeats 1000000 in
/-- After at most one step the path reaches a good prefix. -/
theorem root_step {Q : ℤ} (hQ8 : 8 ≤ Q) {k : ℕ} (hk : k ≤ 2) {q m W : ℝ} (hQ : (Q : ℝ) = q)
    (hm : m = q ^ 2 - 2 * q + k) (hW : W = 2 * q - 2) :
    Hyp q m W ∧ ∃ g : ℤ, (0 : ℝ) ≤ g ∧ (g : ℝ) ≤ W ∧ Good q W (child (V q m) g) := by
  have hq : 8 ≤ q := by rw [← hQ]; exact_mod_cast hQ8
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have H : Hyp q m W := ⟨hq, hW, by linarith, by linarith⟩
  refine ⟨H, ?_⟩
  have hhalf : V q m (q + 1 / 2) = q + 1 - k + 1 / 4 + (3 - 4 * k) / (4 * q - 2) := by
    rw [hm]; exact V_half hq k
  have hden : 0 < 4 * q - 2 := by linarith
  have hr30 : 1 / (4 * q - 2) ≤ 1 / 30 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hr0 : 0 < 1 / (4 * q - 2) := by positivity
  have hq8 : 1 / q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hq
  have hq0 : 0 < 1 / q := by positivity
  have e1 : (3 - 4 * (k : ℝ)) / (4 * q - 2) = (3 - 4 * k) * (1 / (4 * q - 2)) := by ring
  rw [e1] at hhalf
  have hv : Viable W (V q m) := viable_root H (by rw [hhalf]; nlinarith)
  have hR : Reach q m W 0 (V q m) := Reach.zero
  obtain ⟨b, hb⟩ := hR.exists_maxAt H hv
  obtain ⟨hlo, hhi⟩ := root_bounds H hv hb
  rw [hhalf] at hlo hhi
  -- the generic case: the empty tail is itself good
  by_cases hgen : k ≤ 1 ∨ 10 ≤ Q
  · have hf1 : 1 / q ≤ V q m b - ((Q + 1 - k : ℤ) : ℝ) := by
      push_cast
      rw [hQ]
      rcases hgen with h | h
      · have : (k : ℝ) ≤ 1 := by exact_mod_cast h
        nlinarith
      · have h10 : 10 ≤ q := by rw [← hQ]; exact_mod_cast h
        have h38 : 1 / (4 * q - 2) ≤ 1 / 38 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        have h1 : 1 / q ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) h10
        nlinarith
    have hf2 : V q m b - ((Q + 1 - k : ℤ) : ℝ) ≤ 1 - 11 / 5 * (1 / q) := by
      push_cast
      rw [hQ]
      nlinarith
    obtain ⟨g, -, h0, h1, h2⟩ := hR.good_step H hQ hv hb (N := Q + 1 - k) (by omega)
      (by push_cast; rw [hQ, hW]; linarith) hf1 hf2
    exact ⟨g, h0, h1, h2⟩
  · -- the two remaining heights `64` and `81`
    have hk' : k = 2 := by omega
    have hQ' : Q = 8 ∨ Q = 9 := by omega
    subst hk'
    have hc : ((Q - 2 : ℤ) : ℝ) = q - 2 := by push_cast; rw [hQ]
    have hbd : 2 * (11 / 25 : ℝ) * (q + 11 / 25 - 1) ^ 2 < m ∧
        1 / 12 ≤ V q m b - (q - 1) ∧ V q m b - (q - 1) ≤ 1 / 8 ∧
        1 + 1 / q ≤ (q + 11 / 25) * (V q m b - (q - 1)) + 11 / 25 ∧
        (q + 3 / 5) * (V q m b - (q - 1)) + 3 / 5 ≤ 2 - 11 / 5 * (1 / q) := by
      push_cast at hlo hhi hm
      rcases hQ' with h | h
      · have hq' : q = 8 := by rw [← hQ, h]; norm_num
        subst hq'
        norm_num at hlo hhi hm ⊢
        refine ⟨by rw [hm]; norm_num, by linarith, by linarith, by linarith, by linarith⟩
      · have hq' : q = 9 := by rw [← hQ, h]; norm_num
        subst hq'
        norm_num at hlo hhi hm ⊢
        refine ⟨by rw [hm]; norm_num, by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨hd, hf1, hf2, hf3, hf4⟩ := hbd
    have hwid : (9 : ℝ) / 8 ≤ W / (q - 2 / 5) := by have := H.width; linarith
    have hvc : Viable W (child (V q m) (Q - 2)) :=
      hR.child_viable H hv hb (by rw [hc]; linarith) (by rw [hc]; linarith) (by rw [hc]; linarith)
    have hRc : Reach q m W 1 (child (V q m) (Q - 2)) :=
      hR.succ (Q - 2) (by rw [hc]; linarith) (by rw [hc, hW]; linarith)
    obtain ⟨b', hb'⟩ := hRc.exists_maxAt H hvc
    have hI' := hRc.max_mem H hvc hb'
    have hbg : q + 11 / 25 < b := hR.max_gt H hb (by norm_num) hd
    have hupper := (child_max_bounds H hb (hR.max_mem H hv hb) (g := Q - 2)
      (by rw [hc]; linarith) hb' hI').2
    have hlower : b * (V q m b - ((Q - 2 : ℤ) : ℝ)) ≤ child (V q m) (Q - 2) b' := hb'.2.2 b hb.1
    rw [hc] at hupper hlower
    refine ⟨Q - 2, by rw [hc]; linarith, by rw [hc, hW]; linarith, hvc, b', hb', Q + 1, by omega,
      by push_cast; rw [hQ, hW]; linarith, ?_, ?_⟩
    · push_cast
      rw [hQ]
      have h5 : 0 ≤ (b - (q + 11 / 25)) * (V q m b - (q - 1)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · push_cast
      rw [hQ]
      linarith

/-! ### The path of good prefixes and its limit -/

/-- The functions `β U_σ(β)` along a sequence of offsets. -/
def X (q m : ℝ) (g : ℕ → ℤ) : ℕ → ℝ → ℝ
  | 0 => V q m
  | n + 1 => child (X q m g n) (g n)

theorem X_reach {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) (n : ℕ) :
    Reach q m W n (X q m g n) := by
  induction n with
  | zero => exact Reach.zero
  | succ n ih => exact ih.succ (g n) (hg n).1 (hg n).2

/-- `Y` belongs to a good prefix with `x = N + f`, and it is followed by the offset `N` or
`N - 1`. -/
def Level (q W : ℝ) (Y : ℝ → ℝ) (g : ℤ) : Prop :=
  Viable W Y ∧ ∃ b, MaxAt Y b ∧ ∃ N : ℤ, 1 ≤ N ∧ (N : ℝ) ≤ W ∧
    1 / q ≤ Y b - N ∧ Y b - N ≤ 1 - 11 / 5 * (1 / q) ∧ (g = N ∨ g = N - 1)

/-- There is an infinite path all of whose prefixes, from the second on, are good. -/
theorem exists_path {Q : ℤ} (hQ8 : 8 ≤ Q) {k : ℕ} (hk : k ≤ 2) {q m W : ℝ} (hQ : (Q : ℝ) = q)
    (hm : m = q ^ 2 - 2 * q + k) (hW : W = 2 * q - 2) :
    Hyp q m W ∧ ∃ g : ℕ → ℤ, (∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) ∧
      ∀ n, Level q W (X q m g (n + 1)) (g (n + 1)) := by
  classical
  obtain ⟨H, g₀, h0, h1, hgood⟩ := root_step hQ8 hk hQ hm hW
  refine ⟨H, ?_⟩
  let S := {Y : ℝ → ℝ // ∃ n, Reach q m W n Y ∧ Good q W Y}
  have hstep : ∀ s : S, ∃ g : ℤ, ((0 : ℝ) ≤ g ∧ (g : ℝ) ≤ W) ∧ Level q W s.1 g ∧
      ∃ n, Reach q m W n (child s.1 g) ∧ Good q W (child s.1 g) := by
    rintro ⟨Y, n, hY, hv, b, hb, N, hN1, hN2, hf1, hf2⟩
    obtain ⟨g, hgN, hg0, hg1, hg⟩ := hY.good_step H hQ hv hb hN1 hN2 hf1 hf2
    exact ⟨g, ⟨hg0, hg1⟩, ⟨hv, b, hb, N, hN1, hN2, hf1, hf2, hgN⟩, n + 1, hY.succ g hg0 hg1, hg⟩
  choose G hG1 hG2 hG3 using hstep
  let next : S → S := fun s => ⟨child s.1 (G s), hG3 s⟩
  let s₀ : S := ⟨child (V q m) g₀, 1, Reach.zero.succ g₀ h0 h1, hgood⟩
  let sq : ℕ → S := fun n => next^[n] s₀
  let g : ℕ → ℤ := fun n => Nat.casesOn n g₀ fun n => G (sq n)
  have hX : ∀ n, X q m g (n + 1) = (sq n).1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : sq (n + 1) = next (sq n) := Function.iterate_succ_apply' next n s₀
      rw [e]
      change child (X q m g (n + 1)) (g (n + 1)) = child (sq n).1 (G (sq n))
      rw [ih]
  refine ⟨g, ?_, fun n => ?_⟩
  · intro n
    cases n with
    | zero => exact ⟨h0, h1⟩
    | succ n => exact hG1 (sq n)
  · rw [hX n]
    exact hG2 (sq n)

theorem X_closed {g : ℕ → ℤ} {b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    X q m g n b = b ^ n * (V q m b - ∑ i ∈ Finset.range n, (g i : ℝ) * b⁻¹ ^ i) := by
  induction n with
  | zero => simp [X]
  | succ n ih =>
    change b * (X q m g n b - g n) = _
    rw [ih, Finset.sum_range_succ]
    have : b ^ n * b⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb, one_pow]
    linear_combination (b * (g n : ℝ)) * this

/-- The limit `-β² F(1/β)`. -/
def Pinf (q m : ℝ) (g : ℕ → ℤ) (b : ℝ) : ℝ := V q m b - ∑' i, (g i : ℝ) * b⁻¹ ^ i

theorem summable_offsets {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) : Summable fun i => (g i : ℝ) * r ^ i := by
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hg i).1 (by positivity))
    (fun i => mul_le_mul_of_nonneg_right (hg i).2 (by positivity))
    ((summable_geometric_of_lt_one hr0 hr1).mul_left W)

theorem inv_lt_one' {b : ℝ} (hb : 1 < b) : 0 ≤ b⁻¹ ∧ b⁻¹ < 1 :=
  ⟨by positivity, inv_lt_one_of_one_lt₀ hb⟩

/-- `F ≥ 0` on `(0, 1)`. -/
theorem Pinf_nonpos {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W)
    (hL : ∀ n, Viable W (X q m g (n + 1))) {b : ℝ} (hb : 1 < b) : Pinf q m g b ≤ 0 := by
  obtain ⟨hr0, hr1⟩ := inv_lt_one' hb
  have hb0 : 0 < b := by linarith
  have hs := (summable_offsets hg hr0 hr1).hasSum.tendsto_sum_nat
  have h1 : Tendsto (fun n => V q m b - ∑ i ∈ Finset.range (n + 1), (g i : ℝ) * b⁻¹ ^ i) atTop
      (𝓝 (Pinf q m g b)) := ((tendsto_add_atTop_iff_nat 1).2 hs).const_sub _
  have h2 : Tendsto (fun n : ℕ => b⁻¹ ^ (n + 1) * (W * b / (b - 1))) atTop (𝓝 0) := by
    have := ((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)).mul_const
      (W * b / (b - 1))
    simpa using this
  refine le_of_tendsto_of_tendsto' h1 h2 fun n => ?_
  have h3 := (hL n).2 b hb
  rw [X_closed hb0.ne'] at h3
  have h4 : b⁻¹ ^ (n + 1) * (b ^ (n + 1) * (V q m b - ∑ i ∈ Finset.range (n + 1), (g i : ℝ) * b⁻¹ ^ i))
      ≤ b⁻¹ ^ (n + 1) * (W * b / (b - 1)) := by gcongr
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hb0.ne', one_pow, one_mul] at h4

set_option maxHeartbeats 1000000 in
/-- The limit has a zero in `[q + 2/5, q + 3/5]`. -/
theorem exists_anchor (H : Hyp q m W) {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W)
    (hL : ∀ n, Viable W (X q m g (n + 1))) :
    ∃ b, q + 2 / 5 ≤ b ∧ b ≤ q + 3 / 5 ∧ Pinf q m g b = 0 := by
  have hq := H.hq
  have hW := H.W_pos
  set K := Icc (q + 2 / 5) (q + 3 / 5) with hK
  have hK8 : ∀ b ∈ K, 8 ≤ b := fun b hb => by linarith [hb.1]
  have hr : ∀ b ∈ K, 0 ≤ b⁻¹ ∧ b⁻¹ ≤ 1 / 8 := fun b hb => by
    have h8 := hK8 b hb
    refine ⟨by positivity, ?_⟩
    rw [one_div]
    exact inv_anti₀ (by norm_num) h8
  have hcont : ContinuousOn (Pinf q m g) K := by
    refine ContinuousOn.sub ?_ ?_
    · intro b hb
      exact (hasDerivAt_V (q := q) (m := m) (by linarith [hK8 b hb])).continuousAt.continuousWithinAt
    · refine continuousOn_tsum (u := fun n => W * (1 / 8 : ℝ) ^ n) (fun i => ?_) ?_ ?_
      · intro b hb
        have : b ≠ 0 := by linarith [hK8 b hb]
        exact (continuousAt_const.mul ((continuousAt_inv₀ this).pow i)).continuousWithinAt
      · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left W
      · intro i b hb
        obtain ⟨h0, h1⟩ := hr b hb
        rw [Real.norm_of_nonneg (mul_nonneg (hg i).1 (by positivity))]
        exact mul_le_mul (hg i).2 (by gcongr) (by positivity) hW.le
  obtain ⟨b, hbK, hb⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by linarith)) hcont
  refine ⟨b, hbK.1, hbK.2, le_antisymm (Pinf_nonpos hg hL (by linarith [hK8 b hbK])) ?_⟩
  -- the maximum points of the prefixes give values that are almost nonnegative
  have hlow : ∀ n : ℕ, -(8 / 7 * W * (1 / 8) ^ (n + 1)) ≤ Pinf q m g b := by
    intro n
    have hR := X_reach (q := q) (m := m) hg (n + 1)
    obtain ⟨c, hc⟩ := hR.exists_maxAt H (hL n)
    have hcI := hR.max_mem H (hL n) hc
    have hcK : c ∈ K := ⟨hcI.1.le, hcI.2.le⟩
    obtain ⟨hr0, hr8⟩ := hr c hcK
    have hc0 : 0 < c := by linarith [hK8 c hcK]
    have hr1 : c⁻¹ < 1 := by linarith
    refine le_trans ?_ (hb hcK)
    have hpos := hc.2.1
    rw [X_closed hc0.ne'] at hpos
    have h1 : 0 < V q m c - ∑ i ∈ Finset.range (n + 1), (g i : ℝ) * c⁻¹ ^ i :=
      (pos_iff_pos_of_mul_pos hpos).1 (by positivity)
    have hsum := summable_offsets hg hr0 hr1
    have h2 := hsum.sum_add_tsum_nat_add (n + 1)
    have h3 : ∑' i, (g (i + (n + 1)) : ℝ) * c⁻¹ ^ (i + (n + 1)) ≤ ∑' i : ℕ, W * c⁻¹ ^ (n + 1) * c⁻¹ ^ i := by
      refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff (n + 1)).2 hsum)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left _)
      calc (g (i + (n + 1)) : ℝ) * c⁻¹ ^ (i + (n + 1)) ≤ W * c⁻¹ ^ (i + (n + 1)) := by
            gcongr; exact (hg _).2
        _ = W * c⁻¹ ^ (n + 1) * c⁻¹ ^ i := by rw [pow_add]; ring
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at h3
    have h4 : W * c⁻¹ ^ (n + 1) * (1 - c⁻¹)⁻¹ ≤ W * (1 / 8) ^ (n + 1) * (8 / 7) := by
      have : (1 - c⁻¹)⁻¹ ≤ 8 / 7 := by
        have h78 : (7 / 8 : ℝ) ≤ 1 - c⁻¹ := by linarith
        calc (1 - c⁻¹)⁻¹ ≤ (7 / 8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h78
          _ = 8 / 7 := by norm_num
      have h0 : 0 ≤ (1 - c⁻¹)⁻¹ := inv_nonneg.2 (by linarith)
      gcongr
    unfold Pinf
    linarith
  have hlim : Tendsto (fun n : ℕ => -(8 / 7 * W * (1 / 8 : ℝ) ^ (n + 1))) atTop (𝓝 0) := by
    have := (((tendsto_add_atTop_iff_nat 1).2 (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num))).const_mul (8 / 7 * W)).neg
    simpa using this
  exact le_of_tendsto' hlim hlow

/-! ### Tail sums at the anchor -/

/-- The tail sum `∑_{i ≥ 1} g_{n+i} r^i` after the offset with index `n`. -/
def tail (g : ℕ → ℤ) (r : ℝ) (n : ℕ) : ℝ := ∑' i, (g (n + 1 + i) : ℝ) * r ^ (i + 1)

theorem tail_nonneg {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {r : ℝ} (hr : 0 ≤ r)
    (n : ℕ) : 0 ≤ tail g r n :=
  tsum_nonneg fun _ => mul_nonneg (hg _).1 (by positivity)

/-- At the anchor, `β U_σ(β)` is the next offset plus the tail sum. -/
theorem X_anchor {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {b : ℝ} (hb : 1 < b)
    (h0 : Pinf q m g b = 0) (n : ℕ) : X q m g n b = g n + tail g b⁻¹ n := by
  obtain ⟨hr0, hr1⟩ := inv_lt_one' hb
  have hb0 : b ≠ 0 := by linarith
  have hsum := summable_offsets hg hr0 hr1
  have h1 := hsum.sum_add_tsum_nat_add n
  have h2 : V q m b = ∑' i, (g i : ℝ) * b⁻¹ ^ i := by unfold Pinf at h0; linarith
  have h3 : ∑' i, (g (i + n) : ℝ) * b⁻¹ ^ (i + n) = b⁻¹ ^ n * ∑' i, (g (i + n) : ℝ) * b⁻¹ ^ i := by
    rw [← tsum_mul_left]
    exact tsum_congr fun i => by rw [pow_add]; ring
  have hpow : b ^ n * b⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hb0, one_pow]
  have hsn : Summable fun i => (g (i + n) : ℝ) * b⁻¹ ^ i :=
    summable_offsets (g := fun i => g (i + n)) (fun i => hg _) hr0 hr1
  have h4 : ∑' i, (g (i + n) : ℝ) * b⁻¹ ^ i = g n + tail g b⁻¹ n := by
    rw [hsn.tsum_eq_zero_add]
    simp only [zero_add, pow_zero, mul_one, tail]
    congr 1
    exact tsum_congr fun i => by rw [show i + 1 + n = n + 1 + i by ring]
  rw [X_closed hb0, h2, ← h1, h3, h4]
  linear_combination ((g n : ℝ) + tail g b⁻¹ n) * hpow

/-- `S_n = (g_{n+1} + S_{n+1}) / β`. -/
theorem tail_succ {g : ℕ → ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {b : ℝ} (hb : 1 < b)
    (h0 : Pinf q m g b = 0) (n : ℕ) : b * tail g b⁻¹ n = g (n + 1) + tail g b⁻¹ (n + 1) := by
  have h1 := X_anchor hg hb h0 n
  have h2 := X_anchor hg hb h0 (n + 1)
  have h3 : X q m g (n + 1) b = b * (X q m g n b - g n) := rfl
  rw [h1] at h3
  linear_combination h2 - h3

theorem Hyp.width' (H : Hyp q m W) : 2 - 17 / 10 * (1 / q) ≤ W / (q - 2 / 5) := by
  have hq := H.hq
  have h1 : 0 < q - 2 / 5 := by linarith
  rw [le_div_iff₀ h1, H.hW]
  have h2 : 0 < 1 / q := by positivity
  have h3 : 1 / q * q = 1 := by field_simp
  have h4 : 1 / q ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hq
  nlinarith

/-- After an offset `N - 1` the next offset is at least `q`, and at least `q + 1` unless it is
again of the form `N' - 1`. -/
theorem next_offset (H : Hyp q m W) {Q : ℤ} (hQ : (Q : ℝ) = q) {g : ℕ → ℤ}
    (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W)
    (hL : ∀ n, Level q W (X q m g (n + 1)) (g (n + 1))) (n : ℕ) {b : ℝ} {N : ℤ}
    (hb : MaxAt (X q m g (n + 1)) b) (hf : 1 / q ≤ X q m g (n + 1) b - N)
    (hgN : g (n + 1) = N - 1) :
    Q + 1 ≤ g (n + 2) ∨ (g (n + 2) = Q ∧ ∃ b' N', MaxAt (X q m g (n + 2)) b' ∧
      1 / q ≤ X q m g (n + 2) b' - (N' : ℤ) ∧ g (n + 2) = N' - 1) := by
  have hq := H.hq
  have hL' : Level q W (X q m g (n + 2)) (g (n + 2)) := hL (n + 1)
  obtain ⟨hv, b', hb', N', hN1, hN2, hf1, hf2, hor⟩ := hL'
  have hbI := (X_reach (q := q) (m := m) hg (n + 1)).max_mem H (hL n).1 hb
  have h1 : b * (X q m g (n + 1) b - g (n + 1)) ≤ X q m g (n + 2) b' := hb'.2.2 b hb.1
  have hr : 0 < 1 / q := by positivity
  have h2 : q + 1 < X q m g (n + 2) b' := by
    have e : ((g (n + 1) : ℤ) : ℝ) = N - 1 := by rw [hgN]; push_cast; ring
    rw [e] at h1
    have h3 : (q + 2 / 5) * (1 + 1 / q) ≤ b * (X q m g (n + 1) b - (N - 1)) := by
      gcongr
      · linarith
      · linarith [hbI.1]
      · linarith
    have h4 : (q + 2 / 5) * (1 + 1 / q) = q + 1 + 2 / 5 + 2 / 5 * (1 / q) := by
      field_simp
      ring
    linarith
  have h5 : Q < N' := by
    have : (Q : ℝ) < N' := by rw [hQ]; linarith
    exact_mod_cast this
  rcases hor with h | h
  · left; omega
  · rcases lt_or_ge Q (g (n + 2)) with h6 | h6
    · left; omega
    · right
      exact ⟨by omega, b', N', hb', hf1, h⟩

/-- Every level from the second on is descending with margin `1/(2q)` or ascending. -/
theorem level_live (H : Hyp q m W) {Q : ℤ} (hQ : (Q : ℝ) = q) {g : ℕ → ℤ}
    (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W)
    (hL : ∀ n, Level q W (X q m g (n + 1)) (g (n + 1))) {b : ℝ} (hb1 : q + 2 / 5 ≤ b)
    (hb2 : b ≤ q + 3 / 5) (h0 : Pinf q m g b = 0) (n : ℕ) :
    (1 ≤ g (n + 1) ∧ tail g b⁻¹ (n + 1) ≤ W / (b - 1) - 1 - 1 / (2 * q)) ∨
      ((g (n + 1) : ℝ) ≤ W - 1 ∧ 1 ≤ tail g b⁻¹ (n + 1)) := by
  have hq := H.hq
  have hb : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hr0 : 0 ≤ b⁻¹ := by positivity
  obtain ⟨hv, c, hc, N, hN1, hN2, hf1, hf2, hor⟩ := hL n
  rcases hor with h | h
  · left
    refine ⟨by omega, ?_⟩
    have h1 := X_anchor hg hb h0 (n + 1)
    have h2 := hc.2.2 b hb
    have h3 : W / (q - 2 / 5) ≤ W / (b - 1) :=
      div_le_div_of_nonneg_left H.W_pos.le (by linarith) (by linarith)
    have h4 := H.width'
    have h5 : ((g (n + 1) : ℤ) : ℝ) = N := by rw [h]
    have h6 : 1 / (2 * q) = 1 / 2 * (1 / q) := by field_simp
    rw [h6]
    linarith
  · right
    refine ⟨by rw [h]; push_cast; linarith, ?_⟩
    have e1 := tail_succ hg hb h0 (n + 1)
    have t2 := tail_nonneg hg hr0 (n + 2)
    rcases next_offset H hQ hg hL n hc hf1 h with h1 | ⟨h1, c', N', hc', hf', hN'⟩
    · have h2 : q + 1 ≤ (g (n + 2) : ℝ) := by rw [← hQ]; exact_mod_cast h1
      by_contra hcon
      rw [not_le] at hcon
      have : b * tail g b⁻¹ (n + 1) < b * 1 := by gcongr
      linarith
    · have h2 : (g (n + 2) : ℝ) = q := by rw [h1, hQ]
      have e2 := tail_succ hg hb h0 (n + 2)
      have t3 := tail_nonneg hg hr0 (n + 3)
      have h3 : q ≤ (g (n + 3) : ℝ) := by
        rcases next_offset H hQ hg hL (n + 1) hc' hf' hN' with h4 | ⟨h4, -⟩
        · have : ((Q + 1 : ℤ) : ℝ) ≤ g (n + 3) := by exact_mod_cast h4
          push_cast at this
          linarith
        · rw [h4, hQ]
      by_contra hcon
      rw [not_le] at hcon
      -- `b S < b` while `b² S = b q + (g + S) ≥ b q + q > b²`
      have h5 : b * (b * tail g b⁻¹ (n + 1)) = b * q + (g (n + 3) + tail g b⁻¹ (n + 3)) := by
        rw [e1, h2]
        linarith
      have h6 : b * (b * tail g b⁻¹ (n + 1)) < b * (b * 1) := by gcongr
      nlinarith

/-! ### The series -/

/-- The series `1 - 2qz + ∑_{j ≥ 0} a_j z^(j+2)`: here `a j` is the coefficient of degree `j + 2`. -/
def F (q : ℕ) (a : ℕ → ℤ) (z : ℝ) : ℝ := 1 - 2 * q * z + ∑' j, (a j : ℝ) * z ^ (j + 2)

theorem F_differentiableAt (q : ℕ) {a : ℕ → ℤ} {C : ℝ} (ha : ∀ j, |(a j : ℝ)| ≤ C) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) : ∃ D, HasDerivAt (F q a) D z := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hz1
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (ha 0)
  have hu : Summable fun j : ℕ => C * (2 * (((j + 1 : ℕ) : ℝ) ^ 1 * r ^ (j + 1))) := by
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * r ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0.le])
    exact (((summable_nat_add_iff 1).2 h1).mul_left 2).mul_left C
  have hterm : ∀ (j : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      HasDerivAt (fun x : ℝ => (a j : ℝ) * x ^ (j + 2)) ((a j : ℝ) * (((j + 2 : ℕ) : ℝ) * y ^ (j + 1))) y :=
    fun j y _ => (hasDerivAt_pow (j + 2) y).const_mul _
  have hbound : ∀ (j : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖(a j : ℝ) * (((j + 2 : ℕ) : ℝ) * y ^ (j + 1))‖ ≤ C * (2 * (((j + 1 : ℕ) : ℝ) ^ 1 * r ^ (j + 1))) := by
    intro j y hy
    have hy' : |y| ≤ r := (abs_lt.2 hy).le
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Nat.abs_cast]
    have h2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) ^ 1 := by push_cast; linarith
    calc |(a j : ℝ)| * (((j + 2 : ℕ) : ℝ) * |y| ^ (j + 1))
        ≤ C * ((2 * ((j + 1 : ℕ) : ℝ) ^ 1) * r ^ (j + 1)) := by
          gcongr
          exact ha j
      _ = C * (2 * (((j + 1 : ℕ) : ℝ) ^ 1 * r ^ (j + 1))) := by ring
  have h0 : Summable fun j : ℕ => (a j : ℝ) * (0 : ℝ) ^ (j + 2) := by
    have e : (fun j : ℕ => (a j : ℝ) * (0 : ℝ) ^ (j + 2)) = fun _ => 0 := by funext j; simp
    rw [e]
    exact summable_zero
  have hts := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hterm hbound
    (⟨by linarith, hr0⟩ : (0 : ℝ) ∈ Ioo (-r) r) h0 (⟨by linarith, hr1⟩ : z ∈ Ioo (-r) r)
  exact ⟨_, (((hasDerivAt_id z).const_mul (2 * (q : ℝ))).const_sub 1).add hts⟩

/-- `F(z) = -z² Pinf(1/z)` for `0 < z < 1`. -/
theorem F_eq {q : ℕ} {g : ℕ → ℤ} {M : ℤ} (hg : ∀ n, (0 : ℝ) ≤ g n ∧ (g n : ℝ) ≤ W) {z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) :
    F q (fun j => M + g j) z = -(z ^ 2 * Pinf q M g z⁻¹) := by
  have h1 := summable_offsets hg hz0.le hz1
  have h2 := summable_geometric_of_lt_one hz0.le hz1
  have e : ∀ j : ℕ, (((M + g j : ℤ)) : ℝ) * z ^ (j + 2) = z ^ 2 * (M * z ^ j + (g j : ℝ) * z ^ j) := by
    intro j; push_cast; ring
  have h3 : ∑' j : ℕ, (((M + g j : ℤ)) : ℝ) * z ^ (j + 2)
      = z ^ 2 * (M * (1 - z)⁻¹ + ∑' j, (g j : ℝ) * z ^ j) := by
    rw [tsum_congr e, tsum_mul_left, (h2.mul_left (M : ℝ)).tsum_add h1, tsum_mul_left,
      tsum_geometric_of_lt_one hz0.le hz1]
  unfold F Pinf V
  rw [h3, inv_inv]
  have h4 : 1 - z ≠ 0 := by linarith
  have h5 : z⁻¹ - 1 = (1 - z) / z := by field_simp
  rw [h5]
  field_simp
  ring

/-- **Proposition 6.7.** For every `q ≥ 8` and `k ∈ {0, 1, 2}` there is a live square-adjacent
witness at height `h = q² - 2 + k`: a series `F = 1 - 2qz + ∑ a_j z^(j+2)` with integer digits
`m ≤ a_j ≤ h`, `m = q² - 2q + k`, that is nonnegative on `(0, 1)` and has a double zero
`t ∈ (1/(q+1), 1/q)`. Moreover every level `j ≥ 1` is descending with margin `1/(2q)`, or
ascending: with `S = ∑_{i ≥ 1} (a_{j+i} - m) t^i` and `L = (h - m) t/(1 - t)`, either `a_j > m`
and `S ≤ L - 1 - 1/(2q)`, or `a_j < h` and `S ≥ 1`. -/
theorem exists_live_witness (q k : ℕ) (hq : 8 ≤ q) (hk : k ≤ 2) :
    ∃ (a : ℕ → ℤ) (t : ℝ),
      (∀ j, (q : ℤ) ^ 2 - 2 * q + k ≤ a j ∧ a j ≤ (q : ℤ) ^ 2 - 2 + k) ∧
      1 / ((q : ℝ) + 1) < t ∧ t < 1 / (q : ℝ) ∧
      (∀ z, 0 < z → z < 1 → 0 ≤ F q a z) ∧ F q a t = 0 ∧ HasDerivAt (F q a) 0 t ∧
      ∀ j, 1 ≤ j →
        ((q : ℤ) ^ 2 - 2 * q + k < a j ∧
          tail (fun i => a i - ((q : ℤ) ^ 2 - 2 * q + k)) t j
            ≤ (2 * q - 2) * t / (1 - t) - 1 - 1 / (2 * q)) ∨
        (a j < (q : ℤ) ^ 2 - 2 + k ∧
          1 ≤ tail (fun i => a i - ((q : ℤ) ^ 2 - 2 * q + k)) t j) := by
  set M : ℤ := (q : ℤ) ^ 2 - 2 * q + k with hM
  have hMr : ((M : ℤ) : ℝ) = (q : ℝ) ^ 2 - 2 * q + k := by rw [hM]; push_cast; ring
  obtain ⟨H, g, hg, hL⟩ := exists_path (Q := (q : ℤ)) (by exact_mod_cast hq) hk
    (q := (q : ℝ)) (m := (M : ℝ)) (W := 2 * q - 2) (by push_cast; rfl) hMr rfl
  obtain ⟨b, hb1, hb2, h0⟩ := exists_anchor H hg fun n => (hL n).1
  have hq8 : (8 : ℝ) ≤ q := H.hq
  have hb : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  obtain ⟨hr0, hr1⟩ := inv_lt_one' hb
  have hrpos : 0 < b⁻¹ := by positivity
  have hgz : ∀ n, 0 ≤ g n ∧ g n ≤ 2 * (q : ℤ) - 2 := fun n => by
    obtain ⟨h1, h2⟩ := hg n
    constructor
    · exact_mod_cast h1
    · have : ((g n : ℤ) : ℝ) ≤ ((2 * (q : ℤ) - 2 : ℤ) : ℝ) := by push_cast; exact h2
      exact_mod_cast this
  have hdig : ∀ j, M ≤ M + g j ∧ M + g j ≤ (q : ℤ) ^ 2 - 2 + k := fun j => by
    obtain ⟨h1, h2⟩ := hgz j
    constructor
    · linarith
    · rw [hM]; linarith
  have hnonneg : ∀ z, 0 < z → z < 1 → 0 ≤ F q (fun j => M + g j) z := by
    intro z hz0 hz1
    rw [F_eq hg hz0 hz1]
    have h1 : 1 < z⁻¹ := (one_lt_inv₀ hz0).2 hz1
    have := Pinf_nonpos hg (fun n => (hL n).1) h1
    nlinarith [sq_nonneg z]
  have hzero : F q (fun j => M + g j) b⁻¹ = 0 := by
    rw [F_eq hg hrpos hr1, inv_inv, h0]
    simp
  have hbd : ∀ j, |((M + g j : ℤ) : ℝ)| ≤ (q : ℝ) ^ 2 := by
    intro j
    obtain ⟨h1, h2⟩ := hdig j
    have hM0 : 0 ≤ M := by
      have : (0 : ℝ) < M := H.m_pos
      exact_mod_cast this.le
    have h3 : M + g j ≤ (q : ℤ) ^ 2 := by
      have : (k : ℤ) ≤ 2 := by exact_mod_cast hk
      linarith
    rw [abs_of_nonneg (by exact_mod_cast (le_trans hM0 h1))]
    exact_mod_cast h3
  have hder : HasDerivAt (F q (fun j => M + g j)) 0 b⁻¹ := by
    obtain ⟨D, hD⟩ := F_differentiableAt q hbd hrpos hr1
    have hmin : IsLocalMin (F q (fun j => M + g j)) b⁻¹ := by
      filter_upwards [Ioo_mem_nhds hrpos hr1] with x hx
      rw [hzero]
      exact hnonneg x hx.1 hx.2
    have := hmin.hasDerivAt_eq_zero hD
    rwa [this] at hD
  refine ⟨fun j => M + g j, b⁻¹, hdig, ?_, ?_, hnonneg, hzero, hder, ?_⟩
  · rw [one_div]
    exact inv_strictAnti₀ hb0 (by linarith)
  · rw [one_div]
    exact inv_strictAnti₀ (by linarith) (by linarith)
  · intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    have ht : tail (fun i => M + g i - M) b⁻¹ (n + 1) = tail g b⁻¹ (n + 1) := by
      unfold tail
      exact tsum_congr fun i => by push_cast; ring
    have hw : (2 * (q : ℝ) - 2) * b⁻¹ / (1 - b⁻¹) = (2 * q - 2) / (b - 1) := by
      have h1 : 1 - b⁻¹ = (b - 1) / b := by field_simp
      rw [h1]
      field_simp
    have hlive := level_live H (Q := (q : ℤ)) (by push_cast; rfl) hg hL hb1 hb2 h0 n
    rw [ht, hw]
    rcases hlive with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨?_, h2⟩
      change M < M + g (n + 1)
      linarith
    · right
      refine ⟨?_, h2⟩
      have h3 : g (n + 1) ≤ 2 * (q : ℤ) - 3 := by
        have : ((g (n + 1) : ℤ) : ℝ) ≤ ((2 * (q : ℤ) - 3 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      change M + g (n + 1) < _
      rw [hM]
      linarith

end

end Pronic.Live
