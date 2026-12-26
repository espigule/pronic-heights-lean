import Gaps.StartTip

/-!
# Bounds for the derivative of `t f'(t)` from the first digits

`Num.kOk` is a finite computation with the first digits of a series. It gives bounds for `K` (`Ok.kOk_sound`).
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

namespace Num

variable (N : Num)

/-- Bounds for the weight, the moment and the second moment. -/
structure SV where
  y1 : ℕ
  y2 : ℕ
  q1 : ℕ
  q2 : ℕ
  z1 : ℕ
  z2 : ℕ

def prepV (d : ℕ) (s : SV) : SV :=
  ⟨N.t1 * (d * N.U + s.y1) / N.U, N.t2 * (d * N.U + s.y2) / N.U + 1,
    N.t1 * (d * N.U + s.y1) / N.U + N.t1 * s.q1 / N.U,
    N.t2 * (d * N.U + s.y2) / N.U + 1 + (N.t2 * s.q2 / N.U + 1),
    N.t1 * (d * N.U + s.y1) / N.U + N.t1 * (2 * s.q1 + s.z1) / N.U,
    N.t2 * (d * N.U + s.y2) / N.U + 1 + (N.t2 * (2 * s.q2 + s.z2) / N.U + 1)⟩

def encV (Z : ℕ) : List ℕ → SV
  | [] => ⟨0, N.Y, 0, N.Y, 0, Z⟩
  | d :: x => N.prepV d (encV Z x)

/-- The bounds `m0 / md ≤ K ≤ m1 / md` for all series with the first digits `ps`. -/
def kOk (H Z m0 m1 md : ℕ) (ps : List ℕ) : Bool :=
  Nat.blt 0 md && Nat.blt N.t2 N.U && Nat.ble (2 * N.B * N.t2 * (N.U * N.U * N.U)) (Z * ((N.U - N.t2) * (N.U - N.t2) * (N.U - N.t2))) &&
  Nat.ble ((m0 * N.t2 / md + 1 + (N.encV Z ps).z2) * ((N.U - N.t1) * (N.U - N.t1) * (N.U - N.t1)))
    (H * N.t1 * (N.U + N.t1) * (N.U * N.U)) &&
  Nat.ble (H * N.t2 * (N.U + N.t2) * (N.U * N.U))
    ((m1 * N.t1 / md + (N.encV Z ps).z1) * ((N.U - N.t2) * (N.U - N.t2) * (N.U - N.t2)))

end Num

noncomputable section

/-- The second moment `∑ (j+1)² gⱼ t^(j+1)`. -/
def V (g : ℕ → ℤ) (t : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (g n : ℝ) * t ^ (n + 1)

variable {B : ℤ} {g : ℕ → ℤ} {t : ℝ}

theorem summable_V (hg : Bdd B g) (h0 : 0 < t) (h1 : t < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * (g n : ℝ) * t ^ (n + 1) := by
  refine Summable.of_norm_bounded (g := _) (((summable_sq h0 h1).mul_left (B : ℝ)).mul_left t) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0.le _), abs_of_nonneg (sq_nonneg _),
    pow_succ t n]
  have := mul_le_mul_of_nonneg_left (abs_coeff_le hg n)
    (mul_nonneg h0.le (mul_nonneg (sq_nonneg ((n : ℝ) + 1)) (pow_nonneg h0.le n)))
  linarith

theorem V_step (hg : Bdd B g) (h0 : 0 < t) (h1 : t < 1) :
    V g t = W g t + t * (2 * M (S g 1) t + V (S g 1) t) := by
  have hs := bdd_S hg 1
  have s1 := summable_W hs h0 h1
  have s2 := summable_M hs h0 h1
  have s3 := summable_V hs h0 h1
  have e1 : W g t = t * g 0 + t * W (S g 1) t := by rw [W_step hg h0 h1]; ring
  rw [e1, V, (summable_V hg h0 h1).tsum_eq_zero_add, W_eq_tsum, M_eq_tsum hs h0 h1, V]
  have e2 : t * ∑' n : ℕ, (S g 1 n : ℝ) * t ^ (n + 1) +
      t * (2 * (∑' n : ℕ, ((n : ℝ) + 1) * (S g 1 n : ℝ) * t ^ (n + 1)) +
        ∑' n : ℕ, ((n : ℝ) + 1) ^ 2 * (S g 1 n : ℝ) * t ^ (n + 1))
      = ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * (g (n + 1) : ℝ) * t ^ (n + 1 + 1) := by
    rw [← tsum_mul_left (a := (2 : ℝ)), ← (s2.mul_left 2).tsum_add s3, ← mul_add,
      ← s1.tsum_add ((s2.mul_left 2).add s3), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [S]; push_cast; ring
  rw [add_assoc, e2]
  simp; ring

theorem V_nonneg (hg : Dig B g) (h0 : 0 < t) : 0 ≤ V g t :=
  tsum_nonneg fun n => mul_nonneg (mul_nonneg (sq_nonneg _) (by exact_mod_cast (hg n).1)) (pow_nonneg h0.le _)

theorem V_le (hg : Dig B g) (h0 : 0 < t) (h1 : t < 1) : V g t ≤ 2 * B * t / (1 - t) ^ 3 := by
  have h2 := ((hasSum_two h0 h1).mul_left ((B : ℝ) * t))
  have e : (B : ℝ) * t * (2 / (1 - t) ^ 3) = 2 * B * t / (1 - t) ^ 3 := by ring
  rw [e] at h2
  refine hasSum_le (fun n => ?_) (summable_V hg.bdd h0 h1).hasSum h2
  have h3 : (g n : ℝ) ≤ B := by exact_mod_cast (hg n).2
  have h4 : (0 : ℝ) ≤ g n := by exact_mod_cast (hg n).1
  have h5 : (0 : ℝ) ≤ t ^ (n + 1) := pow_nonneg h0.le _
  have h6 : ((n : ℝ) + 1) ^ 2 ≤ (n + 1) * (n + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc ((n : ℝ) + 1) ^ 2 * (g n : ℝ) * t ^ (n + 1) ≤ ((n + 1) * (n + 2)) * B * t ^ (n + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h6 h3 h4 (by positivity)) h5
    _ = _ := by rw [pow_succ]; ring

/-- The second derivative in terms of the digits. -/
theorem K_eq {H : ℕ} {a : ℕ → ℤ} (ha : Bdd H a) (h0 : 0 < t) (h1 : t < 1) :
    K a t * t = H * t * (1 + t) / (1 - t) ^ 3 - V (dig H a 0) t := by
  have h2 := ((hasSum_two h0 h1).sub (hasSum_succ_geom h0 h1)).mul_left ((H : ℝ) * t)
  have h1t : (1 - t) ≠ 0 := by linarith
  have e : (H : ℝ) * t * (2 / (1 - t) ^ 3 - 1 / (1 - t) ^ 2) = H * t * (1 + t) / (1 - t) ^ 3 := by
    field_simp; ring
  rw [e] at h2
  rw [← h2.tsum_eq, V, ← h2.summable.tsum_sub (summable_V (dig_dig ha 0).bdd h0 h1), K, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  simp only [dig]; push_cast; ring

namespace Num

variable {N : Num} {θ ε : ℝ}

theorem Ok.encV_sound (h : N.Ok θ ε t) {Z : ℕ} (hZ : ∀ g, Dig N.B g → N.U * V g t ≤ Z) {x : List ℕ} :
    ∀ {g : ℕ → ℤ}, Dig N.B g → Starts g x →
    In N t g (N.encV Z x).y1 (N.encV Z x).y2 (N.encV Z x).q1 (N.encV Z x).q2 ∧
      ((N.encV Z x).z1 : ℝ) ≤ N.U * V g t ∧ N.U * V g t ≤ (N.encV Z x).z2 := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  induction x with
  | nil =>
    intro g hg _
    have h1 := h.hY g hg
    refine ⟨⟨by simpa [encV] using mul_nonneg hU.le (W_nonneg hg h.t0), ?_,
      by simpa [encV] using mul_nonneg hU.le (M_nonneg hg h.t0), h1⟩,
      by simpa [encV] using mul_nonneg hU.le (V_nonneg hg h.t0), hZ g hg⟩
    exact (mul_le_mul_of_nonneg_left (W_le_M hg h.t0 h.tl) hU.le).trans h1
  | cons d x ih =>
    intro g hg hs
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := ih (hg.shift 1) hs.2
    have hW := W_step hg.bdd h.t0 h.tl
    have hM := M_step hg.bdd h.t0 h.tl
    have hV := V_step hg.bdd h.t0 h.tl
    have hd' : ((g 0 : ℤ) : ℝ) = d := by rw [hs.1]; simp
    rw [hd'] at hW
    have hW0 := W_nonneg (hg.shift 1) h.t0
    have hM0 := M_nonneg (hg.shift 1) h.t0
    have hV0 := V_nonneg (hg.shift 1) h.t0
    have e1 : N.U * W g t = t * (N.U * d + N.U * W (S g 1) t) := by rw [hW]; ring
    have e2 : N.U * M g t = N.U * W g t + t * (N.U * M (S g 1) t) := by rw [hM]; ring
    have e3 : N.U * V g t = N.U * W g t + t * (2 * (N.U * M (S g 1) t) + N.U * V (S g 1) t) := by
      rw [hV]; ring
    have a1 : ((N.t1 * (d * N.U + (N.encV Z x).y1) / N.U : ℕ) : ℝ) ≤ N.U * W g t := by
      rw [e1]; refine h.mul_t1 ?_; push_cast; linarith
    have a2 : N.U * W g t ≤ ((N.t2 * (d * N.U + (N.encV Z x).y2) / N.U + 1 : ℕ) : ℝ) := by
      rw [e1]; refine h.mul_t2 (by positivity) ?_; push_cast; linarith
    refine ⟨⟨a1, a2, ?_, ?_⟩, ?_, ?_⟩
    · simp only [encV, prepV]
      rw [e2, Nat.cast_add]
      exact add_le_add a1 (h.mul_t1 h3)
    · simp only [encV, prepV]
      rw [e2, Nat.cast_add]
      exact add_le_add a2 (h.mul_t2 (mul_nonneg hU.le hM0) h4)
    · simp only [encV, prepV]
      rw [e3, Nat.cast_add]
      exact add_le_add a1 (h.mul_t1 (by push_cast; linarith))
    · simp only [encV, prepV]
      rw [e3, Nat.cast_add]
      exact add_le_add a2 (h.mul_t2 (by positivity) (by push_cast; linarith))

/-- **Soundness of the bounds for `K`.** -/
theorem Ok.kOk_sound (h : N.Ok θ ε t) {H Z m0 m1 md : ℕ} {ps : List ℕ} (hB : N.B = 2 * H)
    (hc : N.kOk H Z m0 m1 md ps = true) {a : ℕ → ℤ} (ha : Bdd H a) (hs : Starts (dig H a 0) ps) :
    (m0 : ℝ) / md ≤ K a t ∧ K a t ≤ (m1 : ℝ) / md := by
  have hU : (0 : ℝ) < N.U := by exact_mod_cast h.U0
  simp only [kOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
  obtain ⟨⟨⟨⟨h1, ht2⟩, h2⟩, h3⟩, h4⟩ := hc
  have hmd : (0 : ℝ) < md := by exact_mod_cast h1
  have h0 := h.t0
  have h1t : 0 < 1 - t := by linarith [h.tl]
  have ht2U : N.t1 ≤ N.U := by
    have : (N.t1 : ℝ) ≤ N.U := h.ht1.trans (mul_le_of_le_one_left hU.le h.tl.le)
    exact_mod_cast this
  have hdg : Dig N.B (dig H a 0) := by rw [hB]; push_cast; exact dig_dig ha 0
  have hu1 : (N.U : ℝ) * (1 - t) ≤ N.U - N.t1 := by linarith [h.ht1]
  have hu10 : 0 < (N.U : ℝ) * (1 - t) := mul_pos hU h1t
  -- the third power
  have p1 : ((N.U : ℝ) * (1 - t)) ^ 3 ≤ (N.U - N.t1) * (N.U - N.t1) * (N.U - N.t1) := by
    have := pow_le_pow_left₀ hu10.le hu1 3
    linarith [this, (by ring : ((N.U : ℝ) - N.t1) ^ 3 = (N.U - N.t1) * (N.U - N.t1) * (N.U - N.t1))]
  have e0 := K_eq ha h0 h.tl
  have key : ∀ x : ℝ, x * (N.U * (1 - t)) ^ 3 = N.U * (N.U * N.U) * (x * (1 - t) ^ 3) := fun x => by ring
  have ht2' : N.t2 ≤ N.U := ht2.le
  have hd : (0 : ℝ) < N.U - N.t2 := by
    have : (N.t2 : ℝ) < N.U := by exact_mod_cast ht2
    linarith
  have hu2 : (N.U : ℝ) - N.t2 ≤ N.U * (1 - t) := by linarith [h.ht2]
  have p2 : ((N.U : ℝ) - N.t2) * (N.U - N.t2) * (N.U - N.t2) ≤ (N.U * (1 - t)) ^ 3 := by
    have := pow_le_pow_left₀ hd.le hu2 3
    linarith [this, (by ring : ((N.U : ℝ) - N.t2) ^ 3 = (N.U - N.t2) * (N.U - N.t2) * (N.U - N.t2))]
  have p20 : 0 < ((N.U : ℝ) - N.t2) * (N.U - N.t2) * (N.U - N.t2) := by positivity
  have hU3 : 0 < (N.U : ℝ) * (N.U * N.U) := by positivity
  have h3t : 0 < (1 - t) ^ 3 := by positivity
  have hZ : ∀ g, Dig N.B g → N.U * V g t ≤ Z := fun g hg => by
    have h5 := V_le hg h0 h.tl
    have h6 : ((2 * N.B * N.t2 * (N.U * N.U * N.U) : ℕ) : ℝ) ≤
        ((Z * ((N.U - N.t2) * (N.U - N.t2) * (N.U - N.t2)) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub ht2'] at h6
    have h7 := (h6.trans (mul_le_mul_of_nonneg_left p2 (Nat.cast_nonneg _)))
    rw [key] at h7
    have h8 : 2 * (N.B : ℝ) * (t * N.U) * (N.U * N.U * N.U) ≤ 2 * N.B * N.t2 * (N.U * N.U * N.U) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.ht2 (by positivity)) (by positivity)
    have h9 : (N.U : ℝ) * (N.U * N.U) * (N.U * (2 * N.B * t)) ≤ N.U * (N.U * N.U) * (Z * (1 - t) ^ 3) := by
      linarith
    have h10 := le_of_mul_le_mul_left h9 hU3
    refine (mul_le_mul_of_nonneg_left h5 hU.le).trans ?_
    push_cast
    rw [← mul_div_assoc, div_le_iff₀ h3t]
    exact h10
  obtain ⟨-, h5, h6⟩ := h.encV_sound hZ hdg hs
  constructor
  · -- lower bound
    have h7 : (((m0 * N.t2 / md + 1 + (N.encV Z ps).z2) * ((N.U - N.t1) * (N.U - N.t1) * (N.U - N.t1)) : ℕ) : ℝ)
        ≤ ((H * N.t1 * (N.U + N.t1) * (N.U * N.U) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast [Nat.cast_sub ht2U] at h7
    have h8 : (m0 : ℝ) / md * (t * N.U) ≤ ((m0 * N.t2 / md + 1 : ℕ) : ℝ) := by
      refine le_div' h1 ?_
      push_cast
      have h9 : (m0 : ℝ) / md * (t * N.U) * md = m0 * (t * N.U) := by field_ring
      rw [h9]
      exact mul_le_mul_of_nonneg_left h.ht2 (Nat.cast_nonneg _)
    push_cast at h8
    set A : ℝ := (m0 : ℝ) / md * (t * N.U) + N.U * V (dig H a 0) t with hA
    have hA0 : 0 ≤ A := add_nonneg (by positivity) (mul_nonneg hU.le (V_nonneg hdg h0))
    have h9 : A * (N.U * (1 - t)) ^ 3 ≤ H * N.t1 * (N.U + N.t1) * (N.U * N.U) :=
      (mul_le_mul (by rw [hA]; linarith) p1 (by positivity) (by positivity)).trans h7
    have h10 : (H : ℝ) * N.t1 * (N.U + N.t1) * (N.U * N.U) ≤ H * (t * N.U) * (N.U + t * N.U) * (N.U * N.U) := by
      have h11 := h.ht1
      gcongr
    rw [key] at h9
    have h11 : (N.U : ℝ) * (N.U * N.U) * (A * (1 - t) ^ 3) ≤ N.U * (N.U * N.U) * (N.U * (H * t * (1 + t))) := by
      linarith
    have h12 := le_of_mul_le_mul_left h11 hU3
    have h13 : A ≤ N.U * (H * t * (1 + t) / (1 - t) ^ 3) := by
      rw [← mul_div_assoc, le_div_iff₀ h3t]; exact h12
    have h14 : (m0 : ℝ) / md * (t * N.U) ≤ K a t * (t * N.U) := by
      have h15 : K a t * (t * N.U) = N.U * (K a t * t) := by ring
      rw [h15, e0]; linarith
    exact le_of_mul_le_mul_right h14 (mul_pos h0 hU)
  · -- upper bound
    have h7 : ((H * N.t2 * (N.U + N.t2) * (N.U * N.U) : ℕ) : ℝ) ≤
        (((m1 * N.t1 / md + (N.encV Z ps).z1) * ((N.U - N.t2) * (N.U - N.t2) * (N.U - N.t2)) : ℕ) : ℝ) := by
      exact_mod_cast h4
    push_cast [Nat.cast_sub ht2'] at h7
    have h8 : ((m1 * N.t1 / md : ℕ) : ℝ) ≤ (m1 : ℝ) / md * (t * N.U) := by
      refine div_le' h1 ?_
      push_cast
      have h9 : (m1 : ℝ) / md * (t * N.U) * md = m1 * (t * N.U) := by field_ring
      rw [h9]
      exact mul_le_mul_of_nonneg_left h.ht1 (Nat.cast_nonneg _)
    set A : ℝ := (m1 : ℝ) / md * (t * N.U) + N.U * V (dig H a 0) t with hA
    have hA0 : 0 ≤ A := add_nonneg (by positivity) (mul_nonneg hU.le (V_nonneg hdg h0))
    have h9 : (H : ℝ) * N.t2 * (N.U + N.t2) * (N.U * N.U) ≤ A * (N.U * (1 - t)) ^ 3 :=
      h7.trans (mul_le_mul (by rw [hA]; linarith) p2 p20.le hA0)
    have h10 : (H : ℝ) * (t * N.U) * (N.U + t * N.U) * (N.U * N.U) ≤ H * N.t2 * (N.U + N.t2) * (N.U * N.U) := by
      have h11 := h.ht2
      have h12 : 0 ≤ t * N.U := mul_nonneg h0.le hU.le
      gcongr
    rw [key] at h9
    have h11 : (N.U : ℝ) * (N.U * N.U) * (N.U * (H * t * (1 + t))) ≤ N.U * (N.U * N.U) * (A * (1 - t) ^ 3) := by
      linarith
    have h12 := le_of_mul_le_mul_left h11 hU3
    have h13 : N.U * (H * t * (1 + t) / (1 - t) ^ 3) ≤ A := by
      rw [← mul_div_assoc, div_le_iff₀ h3t]; exact h12
    have h14 : K a t * (t * N.U) ≤ (m1 : ℝ) / md * (t * N.U) := by
      have h15 : K a t * (t * N.U) = N.U * (K a t * t) := by ring
      rw [h15, e0]; linarith
    exact le_of_mul_le_mul_right h14 (mul_pos h0 hU)

end Num

end

end Pronic.Gaps
