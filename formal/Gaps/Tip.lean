import Gaps.Realize
import Gaps.Greedy

/-!
# Tips, moves and gaps

A *tip* is a double zero `v` of a series `a` which is the least double zero among all series with the
same first coefficients `a 0, …, a n`, and such that, on an interval around `v`, every double zero belongs
to a series with these first coefficients. The remainders of the digits of `a` after degree `n` are then at
most `1 + δ` (`Data.tail_of_min`).

If these digits contain a *pattern*, a digit that can be lowered such that the double zeros obtained in
this way are separated from all others, then there is a tip `v' > v` with a gap to the left of it
(`Data.move`). The numerical statements that are needed are the fields of `Data`; for the heights
`1`, `3`, `4` and `7` they are verified by finite computations.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

/-- All remainders after the first digit are at most `θ`. -/
def Tl (θ t : ℝ) (g : ℕ → ℤ) : Prop := ∀ k, 1 ≤ k → W (S g k) t ≤ θ

/-- The numerical data of a height, and the finite statements about digit sequences. -/
structure Data (H : ℕ) extends Frame H where
  /-- all tips lie in `[l, r]`, all checks are made on `[l, r']` -/
  l : ℝ
  r : ℝ
  r' : ℝ
  /-- slack for the remainders at a tip, and bound for the remainders in the checks -/
  δ : ℝ
  θ : ℝ
  Δ₀ : ℝ
  Lmin : ℝ
  Lmax : ℝ
  μ₁ : ℝ
  μ₂ : ℝ
  ν₁ : ℝ
  ν₂ : ℝ
  Φ : ℝ
  η : ℝ
  /-- least level of a usable pattern -/
  lev : ℕ
  /-- depth of the remainders in `cost`, and number of greedy digits -/
  D : ℕ
  N : ℕ
  /-- `Pat g s`: the digits `g (s-1), g s, …` form a pattern -/
  Pat : (ℕ → ℤ) → ℕ → Prop
  hl : α ≤ l - ρ
  hr : r' + ρ ≤ τ
  hrr : r + XM (2 * H) τ / (1 - τ) * τ ^ (n₀ + 1) / m₀ ≤ r'
  hσ : 0 < σ ∧ σ ≤ 1
  hδ : σ ≤ δ
  hδ1 : 1 + δ < (2 * H + 1) * l
  hδ2 : 2 + δ + 2 * H / (1 - τ) ^ 2 * (r' - l) ≤ (2 * H + 1) * l
  hδ3 : 2 + δ < XM (2 * H) l
  hN : σ < l ^ N * (XM (2 * H) l - 1)
  hDN : D ≤ N
  hθ : 1 + σ / l ^ D ≤ θ
  hθ1 : 1 + δ + 2 * H / (1 - τ) ^ 2 * (r' - l) ≤ θ
  hsmall : ∃ J : ℕ, J * δ + r' ^ J * (XM (2 * H) τ / (1 - τ)) < 1
  herr0 : err < Δ₀
  hL : 0 < Lmin
  hLe : err < Lmin
  hν : 0 < ν₁ ∧ ν₁ < 1 ∧ 0 < ν₂
  hν1 : (1 - μ₁) * m₁ * Lmin ≤ m₀ * (1 - ν₁) * (Lmin - err)
  hμ1 : μ₁ ≤ 1
  hν2 : m₁ * (1 + ν₂) ≤ m₀ * (1 + μ₂)
  hΦ : (1 + ν₂) * Lmax * r' ^ lev ≤ Φ * m₀
  hΦ1 : Φ * m₁ * η ≤ ν₂ * (Lmin - err)
  hΦ0 : 0 < Φ
  hη : ∀ i : ℕ, n₀ < i → ∀ v v' : ℝ, l ≤ v → v ≤ r' → v ≤ v' → v' - v ≤ v ^ i * (Lmax / m₀) → v' ^ i ≤ η * v ^ i
  pat_pos : ∀ g s, Pat g s → 1 ≤ s ∧ 1 ≤ g (s - 1)
  /-- Lowering the weight by an integer lowers the moment. -/
  cost : ∀ t ∈ Icc l r', ∀ g b : ℕ → ℤ, ∀ c : ℤ, ∀ ω : ℝ, Dig (2 * H) g → Dig (2 * H) b →
    (∀ k ≤ D, W (S g k) t ≤ θ) → 1 ≤ c → |ω| ≤ err → W b t = c + W g t + ω → Δ₀ ≤ M b t - M g t
  /-- The double zeros obtained at a pattern are separated from all others. -/
  sep : ∀ t ∈ Icc l r', ∀ g g' : ℕ → ℤ, ∀ s : ℕ, ∀ ω : ℝ, Dig (2 * H) g → Dig (2 * H) g' →
    Tl θ t g → Tl θ t g' → Pat g s → lev ≤ s → 0 ≤ ω → ω ≤ err → W g' t = 1 + W (S g s) t - ω →
    Lmin ≤ M g' t - M (S g s) t ∧ M g' t - M (S g s) t ≤ Lmax ∧
    ∀ (k : ℕ) (c : ℤ) (b : ℕ → ℤ) (ω' e : ℝ), 1 ≤ k → 1 ≤ c → c ≤ g (k - 1) → ¬ (k = s ∧ c = 1) →
      Dig (2 * H) b → 0 ≤ ω' → ω' ≤ err → 0 ≤ e → e ≤ err → W b t = c + W (S g k) t - ω' →
      ¬ ((1 - μ₁) * (t ^ s * (M g' t - M (S g s) t)) ≤ t ^ k * (M b t - M (S g k) t - e) ∧
        t ^ k * (M b t - M (S g k) t - e) ≤ (1 + μ₂) * (t ^ s * (M g' t - M (S g s) t)))
  /-- After the last pattern, the new digits contain a pattern again. -/
  land : ∀ t ∈ Icc l r', ∀ g g' : ℕ → ℤ, ∀ s : ℕ, ∀ ω : ℝ, Dig (2 * H) g → Dig (2 * H) g' →
    Tl θ t g → Tl θ t g' → Pat g s → lev ≤ s → (∀ k, s < k → ¬ Pat g k) → 0 ≤ ω → ω ≤ err →
    W g' t = 1 + W (S g s) t - ω → ∃ k, lev ≤ k ∧ Pat g' k

namespace Data

open Pronic.Gaps.Frame

variable {F : Data H} {a b : ℕ → ℤ} {n : ℕ} {v x : ℝ}

theorem mem_big (hv : v ∈ Icc F.l F.r') : F.α ≤ v - F.ρ ∧ v + F.ρ ≤ F.τ ∧ v ∈ Icc F.α F.τ := by
  have h1 := F.hl
  have h2 := F.hr
  have h3 := F.hρ
  exact ⟨by linarith [hv.1], by linarith [hv.2], by linarith [hv.1], by linarith [hv.2]⟩

theorem l_pos (F : Data H) : 0 < F.l := by linarith [F.hl, F.hρ, F.hα]

/-- The weights at two points of `[l, r']` differ by very little. -/
theorem W_transfer {g : ℕ → ℤ} (hg : Dig (2 * H) g) (hv : v ∈ Icc F.l F.r') (hx : x ∈ Icc F.l F.r') :
    W g x ≤ W g v + 2 * H / (1 - F.τ) ^ 2 * (F.r' - F.l) := by
  have h1 := (mem_big hv).2.2
  have h2 := (mem_big hx).2.2
  have h3 := W_lip hg.bdd (pos h2) (pos h1) h2.2 h1.2 F.hτ
  have h4 : |x - v| ≤ F.r' - F.l := by
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hx.1, hx.2]
  have h5 : ((2 * H : ℤ) : ℝ) / (1 - F.τ) ^ 2 * |x - v| ≤ 2 * H / (1 - F.τ) ^ 2 * (F.r' - F.l) := by
    push_cast
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith [(abs_le.1 (h3.trans h5)).2]

/-- **Tails at a least double zero.** If `v` is the least double zero of the series that agree with `a` up to
the degree `n`, then all remainders of the digits after degree `n + 1` are at most `1 + δ`. -/
theorem tail_of_min (ha : F.Dz a v) (hn : F.n₀ ≤ n) (hv : v ∈ Icc F.l F.r')
    (hmin : ∀ b x, F.Dz b x → (∀ j ≤ n, b j = a j) → v ≤ x)
    (hstart : W (dig H a n) v ≤ (2 * H + 1) * v) : ∀ k, n < k → W (dig H a k) v ≤ 1 + F.δ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨hv1, hv2, hv3⟩ := mem_big hv
  have h0 := pos hv3
  have h1 := lt_one hv3
  have hl0 := F.l_pos
  have hσ := F.hσ.1
  have hσδ := F.hδ
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  set p := W (dig H a k) v with hp
  set c : ℤ := ⌈p - 1 - F.δ⌉ with hc
  have hc1 : 1 ≤ c := Int.one_le_ceil_iff.2 (by linarith)
  have hc2 : (c : ℝ) < p - F.δ := by have := Int.ceil_lt_add_one (p - 1 - F.δ); linarith
  have hc3 : p - 1 - F.δ ≤ c := Int.le_ceil _
  -- the raised digit is admissible
  have hprev : W (dig H a (k - 1)) v ≤ (2 * H + 1) * v := by
    rcases Nat.lt_or_ge n (k - 1) with h | h
    · refine (ih (k - 1) (by omega) h).trans (F.hδ1.le.trans ?_)
      exact mul_le_mul_of_nonneg_left hv.1 (by positivity)
    · rw [show k - 1 = n by omega]; exact hstart
  have hstep : W (dig H a (k - 1)) v = v * ((H - a k : ℤ) + p) := by
    rw [W_step (dig_dig ha.bdd (k - 1)).bdd h0 h1, S_dig, show k - 1 + 1 = k by omega, hp]
    simp only [dig]
    rw [show 0 + (k - 1) + 1 = k by omega]
  have hdig : (H - a k : ℤ) + c ≤ 2 * H := by
    have h2 : v * ((H - a k : ℤ) + p) ≤ v * (2 * H + 1) := by rw [← hstep]; linarith
    have h3 := le_of_mul_le_mul_left h2 h0
    have h4 : (((H - a k : ℤ) + c : ℤ) : ℝ) < ((2 * H + 1 : ℤ) : ℝ) := by push_cast at h3 ⊢; linarith
    have h5 : (H - a k : ℤ) + c < 2 * H + 1 := by exact_mod_cast h4
    omega
  have hac : |a k + (-c)| ≤ H := by
    have := abs_le.1 (ha.bdd k)
    rw [abs_le]; constructor <;> omega
  -- the later digits are greedy
  set q : ℝ := p - c - F.σ with hq
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 + F.δ := by linarith
  have hgd := gd_mem (B := 2 * H) h0 hq0 (by linarith : (1 : ℝ) ≤ 1 + F.δ) hq1 (by
    push_cast
    exact F.hδ1.trans_le (mul_le_mul_of_nonneg_left hv.1 (by positivity)))
  have hWe := W_cut hB hgd h0 h1 F.N
  have hrem := rem_nonneg (v := v) hq0 F.N
  have hrem1 : rem v q F.N ≤ 1 ∨ F.N = 0 := by
    cases hN : F.N with
    | zero => exact Or.inr rfl
    | succ j => exact Or.inl (rem_succ v q j).2.le
  have hXl : XM (2 * H) F.l ≤ XM (2 * H) v := XM_mono hB hv.1 h1
  have hNv : F.σ < v ^ F.N * (XM (2 * H) v - 1) := by
    refine F.hN.trans_le (mul_le_mul (pow_le_pow_left₀ hl0.le hv.1 _) (by linarith) ?_ (by positivity))
    linarith [F.hδ3]
  obtain ⟨b, x, hb, hb1, hb2, hb3⟩ := realize ha (by omega : F.n₀ < k) hv1 hv2 hac
    (cut_dig hB hgd F.N) (L := F.N) (fun j hj => by simp [cut, Nat.not_lt.2 hj]) (by
      rw [hWe, ← hp]; push_cast
      nlinarith [mul_nonneg (pow_nonneg h0.le F.N) hrem]) (by
      rw [hWe, ← hp]; push_cast
      rcases hrem1 with h | h
      · nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg h0.le F.N)]
      · rw [h, pow_zero, one_mul, one_mul]
        simp only [rem]
        linarith [F.hδ3])
  have hvx := hmin b x hb fun j hj => hb1 j (by omega)
  obtain ⟨ω, κ, hω0, hω1, hω2, hκ0, -, hW, hM⟩ := position ha hb hb1 (by omega)
  have hbk : (b k - a k : ℤ) = -c := by rw [hb2]; ring
  rw [hbk, ← hp] at hW
  push_cast at hW
  -- the remainders of the new digits
  have htail : ∀ j ≤ F.D, W (S (dig H b k) j) v ≤ F.θ := fun j hj => by
    have h2 := W_S_of_gd (dig_dig hb.bdd k).bdd h0 h1 (k := j) (q := q) fun i hi => by
      rw [hb3 i (hi.trans_le (hj.trans F.hDN))]
      simp [cut, hi.trans_le (hj.trans F.hDN)]
    rw [h2, hW]
    have h3 : (-(c : ℝ) + p - ω - q) / v ^ j ≤ F.σ / F.l ^ F.D := by
      refine div_le_div₀ hσ.le (by linarith) (by positivity) ?_
      exact (pow_le_pow_of_le_one hl0.le (by linarith [hv.1]) hj).trans (pow_le_pow_left₀ hl0.le hv.1 j)
    cases j with
    | zero =>
      simp only [rem, pow_zero, div_one]
      have h4 : 1 + F.δ ≤ F.θ := by
        refine le_trans ?_ F.hθ1
        have : 0 ≤ 2 * (H : ℝ) / (1 - F.τ) ^ 2 * (F.r' - F.l) := mul_nonneg (by positivity) (by linarith [hv.1, hv.2])
        linarith
      linarith
    | succ j => linarith [(rem_succ v q j).2, F.hθ]
  have h2 := F.cost v hv (dig H b k) (dig H a k) c ω (dig_dig hb.bdd k) (dig_dig ha.bdd k) htail hc1
    (by rw [abs_of_nonneg hω0]; exact hω1) (by rw [hW, ← hp]; ring)
  have h3 : 0 ≤ κ * (x - v) / v ^ k := by
    have := F.hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  have h4 : 0 ≤ (k : ℝ) * ω := by positivity
  have h5 := F.herr0
  have h6 : 0 ≤ F.err := hω0.trans hω1
  linarith

end Data

end

end Pronic.Gaps
