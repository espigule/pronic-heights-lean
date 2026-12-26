import Gaps.Iterate

/-!
# The first tip

Let `l` be the left end of the interval of all tips. We use three facts about series at the single
point `l`:

* a series with a double zero in `[l, r]` has a value and a derivative at `l` that are very small, so that
  the weight and the moment of its digits are known; this determines its first digits;
* some completion of these digits has a double zero next to `l` (`exists_double`);
* the least double zero with these first digits is therefore a tip.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

/-! ### Values at a point next to a double zero -/

/-- The derivative `t f'(t)` changes slowly, for every admissible series. -/
theorem rder_lip {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {x v τ : ℝ} (hx0 : 0 < x) (hv0 : 0 < v) (hx : x ≤ τ)
    (hv : v ≤ τ) (hτ : τ < 1) : |rder c x - rder c v| ≤ 2 * B / (1 - τ) ^ 3 * |x - v| := by
  have hτ0 : 0 < τ := hx0.trans_le hx
  have hB : (0 : ℝ) ≤ B := (abs_nonneg _).trans (abs_coeff_le hc 0)
  have hs : ∀ y : ℝ, 0 < y → y < 1 →
      Summable fun n : ℕ => ((n : ℝ) + 1) * (c (n + 1) : ℝ) * y ^ (n + 1) := fun y h0 h1 => by
    refine ((summable_nat_add_iff 1).2 (summable_rder hc h0 h1)).congr fun n => ?_
    push_cast; ring
  have hx1 := hx.trans_lt hτ
  have hv1 := hv.trans_lt hτ
  rw [rder_eq hc hx0 hx1, rder_eq hc hv0 hv1, ← (hs x hx0 hx1).tsum_sub (hs v hv0 hv1)]
  have hsum := ((hasSum_two hτ0 hτ).mul_left (B : ℝ)).mul_right |x - v|
  have e : 2 * B / (1 - τ) ^ 3 * |x - v| = B * (2 / (1 - τ) ^ 3) * |x - v| := by ring
  rw [e, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hsum fun n => ?_
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hn]
  have h2 := abs_pow_sub_pow_le hx0.le hv0.le hx hv n
  have h3 : (0 : ℝ) ≤ τ ^ n * |x - v| := by positivity
  calc ((n : ℝ) + 1) * |(c (n + 1) : ℝ)| * |x ^ (n + 1) - v ^ (n + 1)|
      ≤ ((n : ℝ) + 1) * B * ((n + 1) * τ ^ n * |x - v|) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (abs_coeff_le hc _) hn) h2 (abs_nonneg _) (by positivity)
    _ ≤ B * ((n + 1) * (n + 2) * τ ^ n) * |x - v| := by
        have : ((n : ℝ) + 1) * (n + 1) ≤ (n + 1) * (n + 2) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right this (mul_nonneg hB h3)]

/-- The value and the derivative at `l` of a series with a double zero at `x`. -/
theorem small_values {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {l x r α τ : ℝ} (hα : 0 < α) (hαl : α ≤ l)
    (hlx : l ≤ x) (hxr : x ≤ r) (hrτ : r ≤ τ) (hτ : τ < 1) (h0 : rval c x = 0) (h1 : rder c x = 0) :
    |rder c l| ≤ 2 * B / (1 - τ) ^ 3 * (r - l) ∧
      |rval c l| ≤ 2 * B / (1 - τ) ^ 3 * (r - l) / α * (r - l) := by
  have hB : (0 : ℝ) ≤ B := (abs_nonneg _).trans (abs_coeff_le hc 0)
  have hl0 : 0 < l := hα.trans_le hαl
  have hC : 0 ≤ 2 * (B : ℝ) / (1 - τ) ^ 3 := by
    have : 0 < 1 - τ := by linarith
    positivity
  have hder : ∀ y ∈ Icc l x, |rder c y| ≤ 2 * B / (1 - τ) ^ 3 * (r - l) := fun y hy => by
    have h2 := rder_lip hc (hl0.trans_le hy.1) (hl0.trans_le hlx) (hy.2.trans (hxr.trans hrτ)) (hxr.trans hrτ) hτ
    rw [h1, sub_zero] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  refine ⟨hder l ⟨le_rfl, hlx⟩, ?_⟩
  have h2 : ‖rval c l - rval c x‖ ≤ 2 * B / (1 - τ) ^ 3 * (r - l) / α * ‖l - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc l x) (f' := fun y => rder c y / y)
      (fun y hy => (hasDerivAt_rval hc (hl0.trans_le hy.1)
        (hy.2.trans_lt ((hxr.trans hrτ).trans_lt hτ))).hasDerivWithinAt) (fun y hy => ?_) (convex_Icc l x)
      ⟨hlx, le_rfl⟩ ⟨le_rfl, hlx⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hl0.trans_le hy.1)]
    exact div_le_div₀ (mul_nonneg hC (by linarith)) (hder y hy) hα (hαl.trans hy.1)
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hC (by linarith)) hα.le))
  rw [abs_le]; constructor <;> linarith

/-- The weight and the moment of all digits, in terms of the value and the derivative. -/
theorem weight_zero {a : ℕ → ℤ} (ha : Bdd H a) (h0 : a 0 = 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    W (dig H a 0) t = 1 + H * t / (1 - t) - rval a t ∧
      M (dig H a 0) t = H * t / (1 - t) ^ 2 - rder a t := by
  -- compare with the constant sequence `H`
  have hc : Bdd H (fun _ => (H : ℤ)) := fun _ => by simp
  have h1t : (1 - t) ≠ 0 := by linarith
  have e1 : rval (fun _ => (H : ℤ)) t = H / (1 - t) := by
    unfold rval; push_cast
    rw [tsum_mul_left, tsum_geometric_of_lt_one ht0.le ht1, div_eq_mul_inv]
  have e2 : rder (fun _ => (H : ℤ)) t = H * t / (1 - t) ^ 2 := by
    rw [rder_eq hc ht0 ht1]
    have h7 := ((hasSum_succ_geom ht0 ht1).mul_left ((H : ℝ) * t)).tsum_eq
    push_cast
    rw [← mul_one_div, ← h7]
    exact tsum_congr fun k => by ring
  have e3 : dig H (fun _ => (H : ℤ)) 0 = fun _ => 0 := by funext j; simp [dig]
  have h2 := rval_diff hc ha (i := 0) (by omega) ht0 ht1
  have h3 := rder_diff hc ha (i := 0) (by omega) ht0 ht1
  rw [e1, e3, W_zero, h0] at h2
  rw [e2, e3, W_zero] at h3
  have e4 : M (fun _ => 0) t = 0 := by simp [M, rval, rder]
  rw [e4] at h3
  constructor
  · have : (H : ℝ) / (1 - t) = H + H * t / (1 - t) := by field_simp; ring
    rw [this] at h2
    push_cast at h2
    linarith
  · push_cast at h3
    linarith

namespace Frame

variable {F : Frame H} {a : ℕ → ℤ}

/-- A lower bound by a parabola, without a double zero. -/
theorem quad_lower (ha : Bdd H a) (hp : ∀ j ≤ F.n₀, a j = F.P j) {u s : ℝ} (hu : u ∈ Icc F.α F.τ)
    (hs : s ∈ Icc F.α F.τ) :
    rval a u - |rder a u| / F.α * |s - u| + F.m₀ / (2 * F.τ) * (s - u) ^ 2 ≤ rval a s := by
  have hτ := F.τ_pos
  have hα := F.hα
  have hm := F.hm
  set E := rder a u with hE
  -- the derivative of the difference with the parabola
  have key : ∀ v w : ℝ, v ∈ Icc F.α F.τ → w ∈ Icc F.α F.τ → v < w → (v = u ∨ w = u) →
      ∃ η, η ∈ Ioo v w ∧ ∃ k, F.m₀ ≤ k ∧
        (rval a w - F.m₀ / (2 * F.τ) * (w - u) ^ 2) - (rval a v - F.m₀ / (2 * F.τ) * (v - u) ^ 2)
          = ((E + k * (η - u)) / η - F.m₀ / F.τ * (η - u)) * (w - v) := by
    intro v w hv hw hvw _
    have hsub : ∀ y ∈ Icc v w, y ∈ Icc F.α F.τ := fun y hy => ⟨hv.1.trans hy.1, hy.2.trans hw.2⟩
    have hd : ∀ y ∈ Icc v w, HasDerivAt (fun y => rval a y - F.m₀ / (2 * F.τ) * (y - u) ^ 2)
        (rder a y / y - F.m₀ / F.τ * (y - u)) y := fun y hy => by
      have h1 := hasDerivAt_rval ha (pos (hsub y hy)) (lt_one (hsub y hy))
      have h2 := (((hasDerivAt_id y).sub_const u).pow 2).const_mul (F.m₀ / (2 * F.τ))
      refine (h1.sub h2).congr_deriv ?_
      simp only [id, Nat.cast_ofNat]; field_simp; ring
    obtain ⟨η, hη, h2⟩ := exists_hasDerivAt_eq_slope
      (fun y => rval a y - F.m₀ / (2 * F.τ) * (y - u) ^ 2) _ hvw
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt) (fun y hy => hd y (Ioo_subset_Icc_self hy))
    obtain ⟨k, h3, -, h5⟩ := rder_mvt ha hp hu (hsub η (Ioo_subset_Icc_self hη))
    refine ⟨η, hη, k, h3, ?_⟩
    rw [hE, ← h5, add_sub_cancel, h2, div_mul_cancel₀ _ (by linarith : w - v ≠ 0)]
  have hEη : ∀ η ∈ Icc F.α F.τ, -(|E| / F.α) ≤ E / η ∧ E / η ≤ |E| / F.α := fun η hη => by
    have h1 : |E / η| ≤ |E| / F.α := by
      rw [abs_div, abs_of_pos (pos hη)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hα hη.1
    exact abs_le.1 h1
  have hkη : ∀ η k : ℝ, η ∈ Icc F.α F.τ → F.m₀ ≤ k → F.m₀ / F.τ ≤ k / η := fun η k hη h1 =>
    div_le_div₀ (hm.le.trans h1) h1 (pos hη) hη.2
  rcases lt_trichotomy s u with h | h | h
  · obtain ⟨η, hη, k, h1, h2⟩ := key s u hs hu h (Or.inr rfl)
    have hη' : η ∈ Icc F.α F.τ := ⟨hs.1.trans hη.1.le, hη.2.le.trans hu.2⟩
    have h3 := (hEη η hη').2
    have h4 := hkη η k hη' h1
    have e : ((E + k * (η - u)) / η - F.m₀ / F.τ * (η - u)) = E / η + (k / η - F.m₀ / F.τ) * (η - u) := by
      field_simp; ring
    have h5 : (k / η - F.m₀ / F.τ) * (η - u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hη.2])
    have h6 : ((E + k * (η - u)) / η - F.m₀ / F.τ * (η - u)) * (u - s) ≤ |E| / F.α * (u - s) :=
      mul_le_mul_of_nonneg_right (by rw [e]; linarith) (by linarith)
    rw [abs_of_neg (by linarith : s - u < 0)]
    rw [← h2, sub_self] at h6
    nlinarith
  · rw [h]; simp
  · obtain ⟨η, hη, k, h1, h2⟩ := key u s hu hs h (Or.inl rfl)
    have hη' : η ∈ Icc F.α F.τ := ⟨hu.1.trans hη.1.le, hη.2.le.trans hs.2⟩
    have h3 := (hEη η hη').1
    have h4 := hkη η k hη' h1
    have e : ((E + k * (η - u)) / η - F.m₀ / F.τ * (η - u)) = E / η + (k / η - F.m₀ / F.τ) * (η - u) := by
      field_simp; ring
    have h5 : 0 ≤ (k / η - F.m₀ / F.τ) * (η - u) := mul_nonneg (by linarith) (by linarith [hη.1])
    have h6 : -(|E| / F.α) * (s - u) ≤ ((E + k * (η - u)) / η - F.m₀ / F.τ * (η - u)) * (s - u) :=
      mul_le_mul_of_nonneg_right (by rw [e]; linarith) (by linarith)
    rw [abs_of_pos (by linarith : 0 < s - u)]
    rw [← h2, sub_self] at h6
    nlinarith

end Frame

end

end Pronic.Gaps
