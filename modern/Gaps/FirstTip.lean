import Gaps.StartTip

/-!
# The first tip, from numerical data

`Data.Init` lists the numerical data. `Data.Init.tip`: the least double zero with the given first digits is a
tip, and its later digits contain a usable pattern.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

namespace Data

open Pronic.Gaps.Frame

/-- Numerical data for the first tip: `w` and `m` are the weight and the moment that remain at `l` after the
digits `ps`. -/
structure Init (F : Data H) (ps : List ℕ) (w m w₁ w₂ y₁ y₂ mup ε₁ ε₂ : ℝ) : Prop where
  hn : F.n₀ = ps.length
  hP : F.P = pre H ps
  hps : ∀ d ∈ ps, d ≤ 2 * H
  hn1 : 1 ≤ ps.length
  hw : rval F.P F.l = F.l ^ F.n₀ * w
  hm : rder F.P F.l = F.l ^ F.n₀ * (m + F.n₀ * w)
  w1 : w₁ ≤ w
  w2 : w ≤ w₂
  m1 : y₁ ≤ m
  m2 : m ≤ y₂
  w0 : 0 ≤ w₁
  y0 : 0 ≤ y₁
  h1 : (y₂ + F.n₀ * w₂) * F.ρ / F.α < w₁
  h2 : w₂ < XM (2 * H) F.l
  h3 : F.l ^ F.n₀ * (XM (2 * H) F.l + (y₂ + F.n₀ * w₂ + F.n₀ * XM (2 * H) F.l + XM (2 * H) F.l / (1 - F.l))
    * F.ρ / F.α) < F.m₀ / (2 * F.τ) * F.ρ ^ 2
  he : F.m₁ / (F.α * F.m₀ ^ 2) *
    (F.n₀ * (XM (2 * H) F.τ / (1 - F.τ) + y₂ + F.n₀ * w₂) ^ 2 * F.l ^ F.n₀) ≤ F.err
  hlr : F.l ≤ F.r
  hε₁ : 2 * H / (1 - F.τ) ^ 3 * (F.r - F.l) ≤ ε₁
  hε₂ : ε₁ / F.α * (F.r - F.l) ≤ ε₂
  forced : ∀ g, Dig (2 * H) g → |W g F.l - (1 + H * F.l / (1 - F.l))| ≤ ε₂ →
    |M g F.l - H * F.l / (1 - F.l) ^ 2| ≤ ε₁ → Starts g ps
  left : ∀ g, Dig (2 * H) g → w₁ - F.err ≤ W g F.l → W g F.l ≤ w₂ → y₂ + F.err < M g F.l
  right : ∀ g, Dig (2 * H) g → W g F.l ≤ w₂ → M g F.l ≤ mup
  dist : F.l ^ F.n₀ * ((mup - y₁) / F.m₀) + F.Φ * F.r' ^ F.n₀ ≤ F.r - F.l
  start : w₂ + 2 * H / (1 - F.τ) ^ 2 * (F.r' - F.l) ≤ (2 * H + 1) * F.l
  pat : ∀ v ∈ Icc F.l F.r', ∀ g, Dig (2 * H) g → Tl F.θ v g →
    w₁ - F.err - 2 * H / (1 - F.τ) ^ 2 * (F.r' - F.l) ≤ W g v →
    W g v ≤ w₂ + 2 * H / (1 - F.τ) ^ 2 * (F.r' - F.l) → ∃ s, F.lev ≤ s ∧ F.Pat g s

variable {F : Data H} {ps : List ℕ} {w m w₁ w₂ y₁ y₂ mup ε₁ ε₂ : ℝ}

/-- **The first tip.** It belongs to the interval `[l, r]`, and one of its patterns is usable. -/
theorem Init.tip (I : F.Init ps w m w₁ w₂ y₁ y₂ mup ε₁ ε₂) :
    ∃ a v s, F.Tip a F.n₀ v F.l F.r ∧ F.lev ≤ s ∧ F.Pat (dig H a F.n₀) s := by
  have hrr := I.hlr.trans F.r_le
  obtain ⟨hl1, hl2, hlI⟩ := mem_big (F := F) (v := F.l) ⟨le_rfl, hrr⟩
  have h0 := pos hlI
  have hl1' := lt_one hlI
  have hτ1 := F.hτ
  have hτ0 := F.τ_pos
  have hα := F.hα
  have hmp := F.hm
  have hρ := F.hρ
  have hw0 : 0 ≤ w := I.w0.trans I.w1
  have hm0 : 0 ≤ m := I.y0.trans I.m1
  have hw20 : 0 ≤ w₂ := hw0.trans I.w2
  have hy20 : 0 ≤ y₂ := hm0.trans I.m2
  have hN : (0 : ℝ) ≤ F.n₀ := Nat.cast_nonneg _
  have hPB : Bdd H F.P := by rw [I.hP]; exact pre_bdd F.hH I.hps
  have hP0 : ∀ j, F.n₀ < j → F.P j = H := fun j hj => by
    rw [I.hP]; exact pre_of_lt (by rw [← I.hn]; exact hj)
  have hpw := pow_pos h0 F.n₀
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have hsum : m + F.n₀ * w ≤ y₂ + F.n₀ * w₂ := add_le_add I.m2 (mul_le_mul_of_nonneg_left I.w2 hN)
  have hsum0 : 0 ≤ m + F.n₀ * w := by positivity
  have hX : 0 < XM (2 * H) F.l := hw20.trans_lt I.h2
  have hXτ : 0 ≤ XM (2 * H) F.τ / (1 - F.τ) :=
    div_nonneg (hX.le.trans (XM_mono hB hlI.2 hτ1)) (by linarith)
  -- existence
  have hex : ∃ f x, F.Dz f x ∧ ∀ j ≤ F.n₀, f j = F.P j := by
    obtain ⟨f, x, hf⟩ := exists_start hPB hP0 hl1 hl2 I.hw I.hm hw0 hm0
      (by
        have h4 : (m + F.n₀ * w) * F.ρ / F.α ≤ (y₂ + F.n₀ * w₂) * F.ρ / F.α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hρ.le) hα.le
        linarith [I.h1, I.w1])
      (I.w2.trans_lt I.h2)
      (by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hpw.le) I.h3
        have h4 : (m + F.n₀ * w + F.n₀ * XM (2 * H) F.l + XM (2 * H) F.l / (1 - F.l)) * F.ρ / F.α ≤
            (y₂ + F.n₀ * w₂ + F.n₀ * XM (2 * H) F.l + XM (2 * H) F.l / (1 - F.l)) * F.ρ / F.α :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hρ.le) hα.le
        linarith)
    exact ⟨f, x, hf, hf.pre⟩
  obtain ⟨a, v, hz, hpre, hmin⟩ := exists_min F.P F.n₀ hex
  -- its position
  obtain ⟨ω, k, hω0, hω1, hω2, hk0, hk1, hW, hM⟩ := locate hz hPB hP0 hlI (by rw [I.hn]; exact I.hn1)
    I.hw I.hm hw0 hm0 (by
      refine le_trans ?_ I.he
      have h4 : (XM (2 * H) F.τ / (1 - F.τ) + m + F.n₀ * w) ^ 2 ≤
          (XM (2 * H) F.τ / (1 - F.τ) + y₂ + F.n₀ * w₂) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h5 : 0 ≤ F.m₁ / (F.α * F.m₀ ^ 2) :=
        div_nonneg (m₁_pos hlI hz.bdd hz.pre).le (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ h5
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hN) hpw.le)
  have hdg := dig_dig hz.bdd F.n₀
  have hk : 0 < k := hmp.trans_le hk0
  have hlv : F.l < v := by
    have h4 := I.left _ hdg (by rw [hW]; linarith [I.w1]) (by rw [hW]; linarith [I.w2])
    have h5 : 0 < k * (v - F.l) / F.l ^ F.n₀ := by linarith [I.m2]
    have h6 : 0 < k * (v - F.l) := by
      by_contra h
      exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hpw.le) (not_le.2 h5)
    linarith [(pos_iff_pos_of_mul_pos h6).1 hk]
  have hvr : v - F.l ≤ F.l ^ F.n₀ * ((mup - y₁) / F.m₀) := by
    have h4 := I.right _ hdg (by rw [hW]; linarith [I.w2])
    have h5 : 0 ≤ F.n₀ * ω := by positivity
    have h6 : k * (v - F.l) / F.l ^ F.n₀ ≤ mup - y₁ := by linarith [I.m1]
    rw [div_le_iff₀ hpw] at h6
    have h7 : F.m₀ * (v - F.l) ≤ k * (v - F.l) := mul_le_mul_of_nonneg_right hk0 (by linarith)
    rw [← mul_div_assoc, le_div_iff₀ hmp]
    linarith
  have hΦ : 0 ≤ F.Φ * F.r' ^ F.n₀ := mul_nonneg F.hΦ0.le (pow_nonneg (h0.le.trans hrr) _)
  have hvr' : v ≤ F.r := by linarith [I.dist]
  have hvI : v ∈ Icc F.l F.r' := ⟨hlv.le, hvr'.trans F.r_le⟩
  have hWv := W_transfer hdg ⟨le_rfl, hrr⟩ hvI
  have hWv' := W_transfer hdg hvI ⟨le_rfl, hrr⟩
  have hprea : ∀ j ≤ F.n₀, a j = F.P j := hpre
  -- the tip
  have T : F.Tip a F.n₀ v F.l F.r := by
    refine ⟨hz, le_rfl, hlv.le, hlI.1, hlv, le_rfl, ?_, ?_, ?_, ?_⟩
    · have h4 : F.Φ * v ^ F.n₀ ≤ F.Φ * F.r' ^ F.n₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0.le.trans hlv.le) hvI.2 _) F.hΦ0.le
      linarith [I.dist]
    · exact fun b x hb h => hmin b x hb fun j hj => (h j hj).trans (hprea j hj)
    · intro b x hb hb0 hb1 hb2 hx1 hx2 j hj
      rw [hprea j hj, I.hP]
      have hrτ : F.r ≤ F.τ := by linarith [F.hr, F.r_le]
      obtain ⟨h4, h5⟩ := small_values hb hα hlI.1 hx1 hx2 hrτ hτ1 hb1 hb2
      obtain ⟨h6, h7⟩ := weight_zero hb hb0 h0 hl1'
      have hrl : 0 ≤ F.r - F.l := by linarith [I.hlr]
      refine starts_pre hb0 (I.forced _ (dig_dig hb 0) ?_ ?_) j (by rw [← I.hn]; exact hj)
      · rw [h6, sub_sub_cancel_left, abs_neg]
        refine h5.trans (le_trans ?_ I.hε₂)
        push_cast
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right I.hε₁ hα.le) hrl
      · rw [h7, sub_sub_cancel_left, abs_neg]
        push_cast at h4
        exact h4.trans I.hε₁
    · refine tail_of_min hz le_rfl hvI
        (fun b x hb h => hmin b x hb fun j hj => (h j hj).trans (hprea j hj)) ?_
      have h4 : (2 * (H : ℝ) + 1) * F.l ≤ (2 * H + 1) * v := mul_le_mul_of_nonneg_left hlv.le (by positivity)
      have h5 := I.start
      have h6 := I.w2
      rw [hW] at hWv
      linarith
  obtain ⟨s, hs1, hs2⟩ := I.pat v hvI _ hdg T.tl (by rw [hW] at hWv'; linarith [I.w1])
    (by rw [hW] at hWv; linarith [I.w2])
  exact ⟨a, v, s, T, hs1, hs2⟩

/-- The conclusion for a height, from numerical data. -/
theorem Init.split (I : F.Init ps w m w₁ w₂ y₁ y₂ mup ε₁ ε₂) : Spec.RealTracesSplit H := by
  obtain ⟨a, v, s, h⟩ := I.tip
  exact F.split ⟨a, F.n₀, v, F.l, F.r, s, h⟩

end Data

end

end Pronic.Gaps
