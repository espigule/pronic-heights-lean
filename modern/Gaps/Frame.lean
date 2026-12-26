import Gaps.Exist

/-!
# Double zeros next to a given double zero

A `Frame` is an interval `[α, τ]` together with a prefix `P 0, …, P n₀` such that every admissible series
with this prefix is strictly convex, in the logarithmic sense, on the interval: the derivative `K` of
`t f'(t)` lies between `m₀ > 0` and `m₁` there. If such a series has a double zero in the interval, then
the double zero is unique, and the positions of the double zeros of two such series can be compared.

* `Frame.position`: if the series agree in the degrees below `i`, then the weights of the digits after `i`
  differ by the change in degree `i`, and the moments differ by the distance of the double zeros.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ} {a b : ℕ → ℤ} {i : ℕ} {s : ℝ}

/-! ### The digits after a degree -/

/-- The digits `H - aₙ` in the degrees `n > k`. -/
def dig (H : ℕ) (a : ℕ → ℤ) (k : ℕ) : ℕ → ℤ := fun j => H - a (j + k + 1)

theorem dig_dig (ha : Bdd H a) (k : ℕ) : Dig (2 * H) (dig H a k) := fun j => by
  have := abs_le.1 (ha (j + k + 1))
  simp only [dig]
  constructor <;> omega

theorem S_dig (a : ℕ → ℤ) (k l : ℕ) : S (dig H a k) l = dig H a (k + l) := by
  funext j; simp only [S, dig]; congr 2; omega

theorem rval_sub_lin {B : ℤ} {f g : ℕ → ℤ} (hf : Bdd B f) (hg : Bdd B g) (h0 : 0 < s) (h1 : s < 1) :
    rval (fun j => f j - g j) s = rval f s - rval g s := by
  unfold rval
  rw [← (summable_rval hf h0 h1).tsum_sub (summable_rval hg h0 h1)]
  exact tsum_congr fun j => by push_cast; ring

theorem rder_sub_lin {B : ℤ} {f g : ℕ → ℤ} (hf : Bdd B f) (hg : Bdd B g) (h0 : 0 < s) (h1 : s < 1) :
    rder (fun j => f j - g j) s = rder f s - rder g s := by
  unfold rder
  rw [← (summable_rder hf h0 h1).tsum_sub (summable_rder hg h0 h1)]
  exact tsum_congr fun j => by push_cast; ring

/-- The shifted difference of two series, in terms of the digits after degree `i`. -/
theorem shift_diff (a b : ℕ → ℤ) (i : ℕ) :
    S (fun j => b (j + i) - a (j + i)) 1 = fun j => dig H a i j - dig H b i j := by
  funext j; simp only [S, dig]
  rw [show j + 1 + i = j + i + 1 by omega]; ring

theorem rval_diff (ha : Bdd H a) (hb : Bdd H b) (h : ∀ j < i, b j = a j) (h0 : 0 < s) (h1 : s < 1) :
    rval b s - rval a s = s ^ i * ((b i - a i : ℤ) + W (dig H a i) s - W (dig H b i) s) := by
  rw [rval_sub_shift hb ha h h0 h1, rval_step (hb.sub_shift ha i) h0 h1, shift_diff a b i, W,
    rval_sub_lin (dig_dig ha i).bdd (dig_dig hb i).bdd h0 h1, Nat.zero_add, W, W]
  ring

theorem rder_diff (ha : Bdd H a) (hb : Bdd H b) (h : ∀ j < i, b j = a j) (h0 : 0 < s) (h1 : s < 1) :
    rder b s - rder a s = s ^ i * (i * ((b i - a i : ℤ) + W (dig H a i) s - W (dig H b i) s)
      - (M (dig H b i) s - M (dig H a i) s)) := by
  have hD : Bdd (2 * H) fun j => b j - a j := hb.sub_shift ha 0
  have hz : ∀ j < i, (fun j => b j - a j) j = 0 := fun j hj => by simp [h j hj]
  have h2 := rval_diff ha hb h h0 h1
  rw [rval_sub_shift hb ha h h0 h1] at h2
  have h3 := mul_left_cancel₀ (pow_pos h0 i).ne' h2
  rw [← rder_sub_lin hb ha h0 h1, rder_shift hD hz h0 h1, h3, rder_step (hb.sub_shift ha i) h0 h1,
    shift_diff a b i, M, rder_sub_lin (dig_dig ha i).bdd (dig_dig hb i).bdd h0 h1,
    rval_sub_lin (dig_dig ha i).bdd (dig_dig hb i).bdd h0 h1, M, M]
  ring

theorem XM_mono {B : ℤ} (hB : 0 ≤ B) {v τ : ℝ} (h : v ≤ τ) (hτ : τ < 1) : XM B v ≤ XM B τ := by
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  unfold XM
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h hB']

/-! ### Frames -/

structure Frame (H : ℕ) where
  /-- the interval -/
  α : ℝ
  τ : ℝ
  /-- the length of the prefix, and the prefix -/
  n₀ : ℕ
  P : ℕ → ℤ
  /-- bounds for the second logarithmic derivative -/
  m₀ : ℝ
  m₁ : ℝ
  /-- a bound for all second-order terms -/
  err : ℝ
  /-- the radius and the margin in `Frame.realize` -/
  ρ : ℝ
  σ : ℝ
  hH : 1 ≤ H
  hα : 0 < α
  hατ : α ≤ τ
  hτ : τ < 1
  hm : 0 < m₀
  hP : P 0 = 1
  hK : ∀ a, Bdd H a → (∀ j ≤ n₀, a j = P j) → ∀ s ∈ Icc α τ, m₀ ≤ K a s ∧ K a s ≤ m₁
  herr : ∀ i : ℕ, n₀ < i → m₁ / (α * m₀ ^ 2) *
    (i * (XM (2 * H) τ / (1 - τ) + i * (2 * H + XM (2 * H) τ)) ^ 2 * τ ^ i) ≤ err
  hρ : 0 < ρ
  hρ1 : τ ^ (n₀ + 1) * (2 * H + XM (2 * H) τ) < m₀ / (2 * τ) * ρ ^ 2
  hρ2 : 2 * (2 * H / (1 - τ) ^ 2 * ρ) < σ
  hov : 1 ≤ 2 * (H : ℝ) * (α / (1 - α))

namespace Frame

variable (F : Frame H)

/-- `a` begins with the prefix and has a double zero at `x`. -/
structure Dz (a : ℕ → ℤ) (x : ℝ) : Prop where
  bdd : Bdd H a
  pre : ∀ j ≤ F.n₀, a j = F.P j
  mem : x ∈ Icc F.α F.τ
  val : rval a x = 0
  der : rder a x = 0

variable {F}

theorem pos (hs : s ∈ Icc F.α F.τ) : 0 < s := F.hα.trans_le hs.1

theorem lt_one (hs : s ∈ Icc F.α F.τ) : s < 1 := hs.2.trans_lt F.hτ

theorem τ_pos (F : Frame H) : 0 < F.τ := F.hα.trans_le F.hατ

theorem m₁_pos (hs : s ∈ Icc F.α F.τ) {a : ℕ → ℤ} (ha : Bdd H a) (hp : ∀ j ≤ F.n₀, a j = F.P j) :
    0 < F.m₁ := F.hm.trans_le ((F.hK a ha hp s hs).1.trans (F.hK a ha hp s hs).2)

/-- The mean value theorem for `t f'(t)`. -/
theorem rder_mvt (ha : Bdd H a) (hp : ∀ j ≤ F.n₀, a j = F.P j) {x : ℝ} (hx : x ∈ Icc F.α F.τ)
    (hs : s ∈ Icc F.α F.τ) : ∃ k, F.m₀ ≤ k ∧ k ≤ F.m₁ ∧ rder a s - rder a x = k * (s - x) := by
  have key : ∀ u v : ℝ, u ∈ Icc F.α F.τ → v ∈ Icc F.α F.τ → u < v →
      ∃ k, F.m₀ ≤ k ∧ k ≤ F.m₁ ∧ rder a v - rder a u = k * (v - u) := by
    intro u v hu hv huv
    have hsub : ∀ y ∈ Icc u v, y ∈ Icc F.α F.τ := fun y hy => ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩
    obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope (rder a) (K a) huv
      (fun y hy => (hasDerivAt_rder ha (pos (hsub y hy)) (lt_one (hsub y hy))).continuousAt.continuousWithinAt)
      (fun y hy => hasDerivAt_rder ha (pos (hsub y (Ioo_subset_Icc_self hy)))
        (lt_one (hsub y (Ioo_subset_Icc_self hy))))
    obtain ⟨h3, h4⟩ := F.hK a ha hp c (hsub c (Ioo_subset_Icc_self hc))
    refine ⟨K a c, h3, h4, ?_⟩
    rw [h2, div_mul_cancel₀ _ (by linarith : v - u ≠ 0)]
  rcases lt_trichotomy s x with h | h | h
  · obtain ⟨k, h1, h2, h3⟩ := key s x hs hx h
    exact ⟨k, h1, h2, by linarith⟩
  · obtain ⟨h3, h4⟩ := F.hK a ha hp s hs
    exact ⟨K a s, h3, h4, by rw [h]; ring⟩
  · exact key x s hx hs h

/-- The value of the series away from its double zero. -/
theorem Dz.rval_bounds {x : ℝ} (ha : F.Dz a x) (hs : s ∈ Icc F.α F.τ) :
    F.m₀ / (2 * F.τ) * (s - x) ^ 2 ≤ rval a s ∧ rval a s ≤ F.m₁ / F.α * (s - x) ^ 2 := by
  have hτ := F.τ_pos
  have hα := F.hα
  have hm := F.hm
  have hm1 := m₁_pos hs ha.bdd ha.pre
  -- the derivative of the difference with a parabola
  have key : ∀ c : ℝ, ∀ u v : ℝ, u ∈ Icc F.α F.τ → v ∈ Icc F.α F.τ → u < v → (u = x ∨ v = x) →
      ∃ η, η ∈ Ioo u v ∧ ∃ k, F.m₀ ≤ k ∧ k ≤ F.m₁ ∧
        (rval a v - c * (v - x) ^ 2) - (rval a u - c * (u - x) ^ 2)
          = (k * (η - x) / η - 2 * c * (η - x)) * (v - u) := by
    intro c u v hu hv huv _
    have hsub : ∀ y ∈ Icc u v, y ∈ Icc F.α F.τ := fun y hy => ⟨hu.1.trans hy.1, hy.2.trans hv.2⟩
    have hd : ∀ y ∈ Icc u v, HasDerivAt (fun y => rval a y - c * (y - x) ^ 2)
        (rder a y / y - 2 * c * (y - x)) y := fun y hy => by
      have h1 := hasDerivAt_rval ha.bdd (pos (hsub y hy)) (lt_one (hsub y hy))
      have h2 := (((hasDerivAt_id y).sub_const x).pow 2).const_mul c
      refine (h1.sub h2).congr_deriv ?_
      simp only [id, Nat.cast_ofNat]; ring
    obtain ⟨η, hη, h2⟩ := exists_hasDerivAt_eq_slope (fun y => rval a y - c * (y - x) ^ 2) _ huv
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => hd y (Ioo_subset_Icc_self hy))
    obtain ⟨k, h3, h4, h5⟩ := rder_mvt ha.bdd ha.pre ha.mem (hsub η (Ioo_subset_Icc_self hη))
    rw [ha.der, sub_zero] at h5
    refine ⟨η, hη, k, h3, h4, ?_⟩
    rw [← h5, h2, div_mul_cancel₀ _ (by linarith : v - u ≠ 0)]
  have hkη : ∀ η k : ℝ, η ∈ Icc F.α F.τ → F.m₀ ≤ k → k ≤ F.m₁ →
      F.m₀ / F.τ ≤ k / η ∧ k / η ≤ F.m₁ / F.α := fun η k hη h1 h2 =>
    ⟨div_le_div₀ (hm.le.trans h1) h1 (pos hη) hη.2, div_le_div₀ hm1.le h2 hα hη.1⟩
  have e1 : 2 * (F.m₀ / (2 * F.τ)) = F.m₀ / F.τ := by field_ring
  rcases lt_trichotomy s x with h | h | h
  · constructor
    · obtain ⟨η, hη, k, h1, h2, h3⟩ := key (F.m₀ / (2 * F.τ)) s x hs ha.mem h (Or.inr rfl)
      have hη' : η ∈ Icc F.α F.τ := ⟨hs.1.trans hη.1.le, hη.2.le.trans ha.mem.2⟩
      have h4 := (hkη η k hη' h1 h2).1
      rw [ha.val, e1, mul_div_right_comm, ← sub_mul] at h3
      have h5 : (k / η - F.m₀ / F.τ) * (η - x) * (x - s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hη.2]))
          (by linarith)
      rw [← h3] at h5
      nlinarith
    · obtain ⟨η, hη, k, h1, h2, h3⟩ := key 0 s x hs ha.mem h (Or.inr rfl)
      have hη' : η ∈ Icc F.α F.τ := ⟨hs.1.trans hη.1.le, hη.2.le.trans ha.mem.2⟩
      have h4 := (hkη η k hη' h1 h2).2
      have h6 : 0 ≤ k / η := div_nonneg (hm.le.trans h1) (pos hη').le
      rw [ha.val, mul_div_right_comm] at h3
      have h5 : k / η * ((x - η) * (x - s)) ≤ F.m₁ / F.α * (x - s) ^ 2 := by
        have h7 : (x - η) * (x - s) ≤ (x - s) ^ 2 := by nlinarith [hη.1, hη.2]
        have h8 : 0 ≤ (x - η) * (x - s) := mul_nonneg (by linarith [hη.2]) (by linarith)
        exact mul_le_mul h4 h7 h8 (h6.trans h4)
      nlinarith
  · rw [h, ha.val]; simp
  · constructor
    · obtain ⟨η, hη, k, h1, h2, h3⟩ := key (F.m₀ / (2 * F.τ)) x s ha.mem hs h (Or.inl rfl)
      have hη' : η ∈ Icc F.α F.τ := ⟨ha.mem.1.trans hη.1.le, hη.2.le.trans hs.2⟩
      have h4 := (hkη η k hη' h1 h2).1
      rw [ha.val, e1, mul_div_right_comm, ← sub_mul] at h3
      have h5 : 0 ≤ (k / η - F.m₀ / F.τ) * (η - x) * (s - x) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith [hη.1])) (by linarith)
      rw [← h3] at h5
      nlinarith
    · obtain ⟨η, hη, k, h1, h2, h3⟩ := key 0 x s ha.mem hs h (Or.inl rfl)
      have hη' : η ∈ Icc F.α F.τ := ⟨ha.mem.1.trans hη.1.le, hη.2.le.trans hs.2⟩
      have h4 := (hkη η k hη' h1 h2).2
      have h6 : 0 ≤ k / η := div_nonneg (hm.le.trans h1) (pos hη').le
      rw [ha.val, mul_div_right_comm] at h3
      have h5 : k / η * ((η - x) * (s - x)) ≤ F.m₁ / F.α * (s - x) ^ 2 := by
        have h7 : (η - x) * (s - x) ≤ (s - x) ^ 2 := by nlinarith [hη.1, hη.2]
        have h8 : 0 ≤ (η - x) * (s - x) := mul_nonneg (by linarith [hη.1]) (by linarith)
        exact mul_le_mul h4 h7 h8 (h6.trans h4)
      nlinarith

theorem Dz.rval_nonneg {x : ℝ} (ha : F.Dz a x) (hs : s ∈ Icc F.α F.τ) : 0 ≤ rval a s :=
  (mul_nonneg (div_nonneg F.hm.le (by linarith [F.τ_pos])) (sq_nonneg _)).trans (ha.rval_bounds hs).1

/-- The double zero of a series in the interval is unique. -/
theorem Dz.unique {x y : ℝ} (ha : F.Dz a x) (hb : F.Dz a y) : x = y := by
  obtain ⟨k, h1, -, h3⟩ := rder_mvt ha.bdd ha.pre ha.mem hb.mem
  rw [ha.der, hb.der, sub_zero] at h3
  rcases mul_eq_zero.1 h3.symm with h | h
  · linarith [F.hm]
  · linarith

/-- **Position.** Compare a double zero `x` of `b` with a double zero `v` of `a`. -/
theorem position {v x : ℝ} (ha : F.Dz a v) (hb : F.Dz b x) (h : ∀ j < i, b j = a j) (hi : F.n₀ < i) :
    ∃ ω k : ℝ, 0 ≤ ω ∧ ω ≤ F.err ∧ i * ω ≤ F.err ∧ F.m₀ ≤ k ∧ k ≤ F.m₁ ∧
      W (dig H b i) v = (b i - a i : ℤ) + W (dig H a i) v - ω ∧
      M (dig H b i) v - M (dig H a i) v = k * (x - v) / v ^ i + i * ω := by
  have h0 := pos ha.mem
  have h1 := lt_one ha.mem
  have hτ := F.τ_pos
  have hτ1 := F.hτ
  have hm := F.hm
  have hα := F.hα
  have hm1 := m₁_pos ha.mem ha.bdd ha.pre
  have hpw := pow_pos h0 i
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  obtain ⟨k, hk0, hk1, hk⟩ := rder_mvt hb.bdd hb.pre hb.mem ha.mem
  rw [hb.der, sub_zero] at hk
  have hv := rval_diff ha.bdd hb.bdd h h0 h1
  have hd := rder_diff ha.bdd hb.bdd h h0 h1
  rw [ha.val, sub_zero] at hv
  rw [ha.der, sub_zero, hk] at hd
  set ω : ℝ := (b i - a i : ℤ) + W (dig H a i) v - W (dig H b i) v with hω
  have hω0 : 0 ≤ ω := by
    have := hb.rval_nonneg ha.mem
    rw [hv] at this
    exact nonneg_of_mul_nonneg_right this hpw
  set X := XM (2 * H) F.τ with hX
  have hda := dig_dig ha.bdd i
  have hdb := dig_dig hb.bdd i
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have hXv : XM (2 * H) v ≤ X := XM_mono hB ha.mem.2 hτ1
  have hX0 : 0 ≤ X := (XM_nonneg hda h0 h1).trans hXv
  have hωX : ω ≤ 2 * H + X := by
    have h2 := W_le hda h0 h1
    have h3 := W_nonneg hdb h0
    have h4 : ((b i - a i : ℤ) : ℝ) ≤ 2 * H := by
      have h5 := (abs_le.1 (hb.bdd i)).2
      have h6 := (abs_le.1 (ha.bdd i)).1
      exact_mod_cast (by omega : b i - a i ≤ 2 * (H : ℤ))
    rw [hω]; push_cast at h4 hXv ⊢; linarith
  have hM : M (dig H b i) v - M (dig H a i) v = k * (x - v) / v ^ i + i * ω := by
    have h2 : k * (v - x) = v ^ i * (i * ω - (M (dig H b i) v - M (dig H a i) v)) := hd
    field_simp
    linarith
  -- a first bound for the distance
  have hY : ∀ g, Dig (2 * H) g → 0 ≤ M g v ∧ M g v ≤ X / (1 - F.τ) := fun g hg => by
    refine ⟨M_nonneg hg h0, (M_le hg h0 h1).trans ?_⟩
    exact div_le_div₀ hX0 hXv (by linarith) (by linarith [ha.mem.2])
  obtain ⟨hy1, hy2⟩ := hY _ hda
  obtain ⟨hy3, hy4⟩ := hY _ hdb
  set Y := X / (1 - F.τ) with hYdef
  have hY0 : 0 ≤ Y := hy1.trans hy2
  have hR0 : 0 ≤ Y + i * (2 * H + X) := by positivity
  have hdist : |x - v| ≤ v ^ i * ((Y + i * (2 * H + X)) / F.m₀) := by
    have h2 : k * |x - v| / v ^ i = |M (dig H b i) v - M (dig H a i) v - i * ω| := by
      rw [hM, add_sub_cancel_right, abs_div, abs_mul, abs_of_pos (hm.trans_le hk0), abs_of_pos hpw]
    have h3 : |M (dig H b i) v - M (dig H a i) v - i * ω| ≤ Y + i * (2 * H + X) := by
      have h4 : (i : ℝ) * ω ≤ i * (2 * H + X) := mul_le_mul_of_nonneg_left hωX (by linarith)
      have h5 : 0 ≤ (i : ℝ) * ω := by positivity
      rw [abs_le]
      constructor <;> linarith
    rw [← h2, div_le_iff₀ hpw] at h3
    have h6 : F.m₀ * |x - v| ≤ (Y + i * (2 * H + X)) * v ^ i :=
      (mul_le_mul_of_nonneg_right hk0 (abs_nonneg _)).trans h3
    rw [← mul_div_assoc, le_div_iff₀ hm]
    linarith
  -- the second-order term
  have hωi : (i : ℝ) * ω ≤ F.err := by
    have h2 := (hb.rval_bounds ha.mem).2
    rw [hv] at h2
    have h3 : (v - x) ^ 2 ≤ (v ^ i * ((Y + i * (2 * H + X)) / F.m₀)) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    have h4 : v ^ i * ω ≤ v ^ i * (F.m₁ / F.α * (v ^ i * ((Y + i * (2 * H + X)) / F.m₀) ^ 2)) := by
      refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
      ring
    have h5 := le_of_mul_le_mul_left h4 hpw
    have h6 : v ^ i ≤ F.τ ^ i := pow_le_pow_left₀ h0.le ha.mem.2 i
    refine le_trans ?_ (F.herr i hi)
    calc (i : ℝ) * ω ≤ i * (F.m₁ / F.α * (F.τ ^ i * ((Y + i * (2 * H + X)) / F.m₀) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by linarith)
          gcongr
      _ = _ := by rw [hYdef, hX]; field_ring
  exact ⟨ω, k, hω0, le_trans (by nlinarith) hωi, hωi, hk0, hk1, by rw [hω]; ring, hM⟩

end Frame

end

end Pronic.Gaps
