import Gaps.Start
import Gaps.Valid

/-!
# The first tip: existence and position

`Frame.exists_start`: the given digits have a completion with a double zero next to `l`. `Frame.locate`: the
position of such a double zero, from the weight and the moment of the later digits at `l`.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

/-- The weight and the moment of the constant sequence. -/
theorem const_values (B : ℤ) (hB : 0 ≤ B) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    W (fun _ => B) t = XM B t ∧ M (fun _ => B) t = XM B t / (1 - t) := by
  have hb : Bdd B (fun _ => B) := fun _ => by simp [abs_of_nonneg hB]
  constructor
  · have h5 := W_append (s := t) hB (e := fun _ => 0) (e' := fun _ => B) (L := 0)
      (fun _ => ⟨le_rfl, hB⟩) (fun _ _ => rfl) (fun j hj => absurd hj (by omega)) (fun j _ => rfl) h0 h1
    rw [h5, W_zero]; ring
  · rw [M_eq_tsum hb h0 h1]
    have h7 := ((hasSum_succ_geom h0 h1).mul_left ((B : ℝ) * t)).tsum_eq
    rw [XM, div_div, ← pow_two, ← mul_one_div, ← h7]
    exact tsum_congr fun k => by ring

namespace Frame

variable {F : Frame H} {l w m : ℝ}

theorem M_zero (t : ℝ) : M (fun _ => 0) t = 0 := by simp [M, rval, rder]

/-- **Existence.** The smallest completion of the prefix has a double zero next to `l`. -/
theorem exists_start (hP : Bdd H F.P) (hP0 : ∀ j, F.n₀ < j → F.P j = H) (hl : F.α ≤ l - F.ρ)
    (hr : l + F.ρ ≤ F.τ) (hw : rval F.P l = l ^ F.n₀ * w) (hm : rder F.P l = l ^ F.n₀ * (m + F.n₀ * w))
    (hw0 : 0 ≤ w) (hm0 : 0 ≤ m) (h1 : (m + F.n₀ * w) * F.ρ / F.α < w) (h2 : w < XM (2 * H) l)
    (h3 : l ^ F.n₀ * (XM (2 * H) l + (m + F.n₀ * w + F.n₀ * XM (2 * H) l + XM (2 * H) l / (1 - l)) * F.ρ / F.α)
      < F.m₀ / (2 * F.τ) * F.ρ ^ 2) : ∃ f x, F.Dz f x := by
  have hρ := F.hρ
  have hα := F.hα
  have hτ := F.τ_pos
  have hmem : ∀ s : ℝ, |s - l| ≤ F.ρ → s ∈ Icc F.α F.τ := fun s hs => by
    have := abs_le.1 hs
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hlI : l ∈ Icc F.α F.τ := hmem l (by simpa using hρ.le)
  have h0 := pos hlI
  have hl1 := lt_one hlI
  have hpw := pow_pos h0 F.n₀
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have hlowB := bdd_low hP F.n₀
  have hlowP : ∀ j ≤ F.n₀, low H F.P F.n₀ j = F.P j := fun j hj => low_of_le hj
  have ed : dig H F.P F.n₀ = fun _ => 0 := by
    funext j; simp only [dig]; rw [hP0 _ (by omega), sub_self]
  have el : dig H (low H F.P F.n₀) F.n₀ = fun _ => 2 * (H : ℤ) := by
    funext j; simp only [dig]; rw [low_of_lt (by omega)]; ring
  obtain ⟨c1, c2⟩ := const_values (2 * H) hB h0 hl1
  have hN : (0 : ℝ) ≤ F.n₀ := Nat.cast_nonneg _
  have hX : 0 < XM (2 * H) l := hw0.trans_lt h2
  have hY : 0 ≤ XM (2 * H) l / (1 - l) := div_nonneg hX.le (by linarith)
  -- the value and the derivative of the smallest completion
  have v1 : rval (low H F.P F.n₀) l = l ^ F.n₀ * (w - XM (2 * H) l) := by
    have h4 := rval_diff hP hlowB (i := F.n₀) (fun j hj => hlowP j hj.le) h0 hl1
    rw [ed, el, c1, W_zero, hlowP _ le_rfl, hw] at h4
    push_cast at h4 ⊢; linarith
  have v2 : rder (low H F.P F.n₀) l
      = l ^ F.n₀ * (m + F.n₀ * w - F.n₀ * XM (2 * H) l - XM (2 * H) l / (1 - l)) := by
    have h4 := rder_diff hP hlowB (i := F.n₀) (fun j hj => hlowP j hj.le) h0 hl1
    rw [ed, el, c1, c2, W_zero, M_zero, hlowP _ le_rfl, hm] at h4
    push_cast at h4 ⊢; linarith
  obtain ⟨f, x, hfB, hfc, hx, hx0, hx1⟩ := exists_double F.hH hP F.n₀ hP0 hρ
    (fun s hs => ⟨pos (hmem s hs), lt_one (hmem s hs)⟩) (fun s hs => one_le_over (hmem s hs))
    (fun s hs => by
      -- the largest completion is positive
      have h4 := quad_lower hP (fun _ _ => rfl) hlI (hmem s hs)
      have h5 : 0 ≤ F.m₀ / (2 * F.τ) * (s - l) ^ 2 :=
        mul_nonneg (div_nonneg F.hm.le (by linarith)) (sq_nonneg _)
      have h6 : |rder F.P l| / F.α * |s - l| ≤ l ^ F.n₀ * ((m + F.n₀ * w) * F.ρ / F.α) := by
        rw [hm, abs_of_nonneg (mul_nonneg hpw.le (by positivity))]
        have h7 : 0 ≤ l ^ F.n₀ * (m + F.n₀ * w) / F.α := by positivity
        refine (mul_le_mul_of_nonneg_left hs h7).trans (le_of_eq (by ring))
      have h7 := mul_lt_mul_of_pos_left h1 hpw
      rw [hw] at h4
      linarith)
    (by rw [v1]; exact mul_neg_of_pos_of_neg hpw (by linarith))
    (fun s hs => by
      have h4 := quad_lower hlowB hlowP hlI (hmem s hs.le)
      have h5 : (s - l) ^ 2 = F.ρ ^ 2 := by rw [← sq_abs, hs]
      rw [h5, hs, v1, v2] at h4
      have h6 : |l ^ F.n₀ * (m + F.n₀ * w - F.n₀ * XM (2 * H) l - XM (2 * H) l / (1 - l))|
          ≤ l ^ F.n₀ * (m + F.n₀ * w + F.n₀ * XM (2 * H) l + XM (2 * H) l / (1 - l)) := by
        rw [abs_mul, abs_of_pos hpw]
        refine mul_le_mul_of_nonneg_left ?_ hpw.le
        have h7 : 0 ≤ (F.n₀ : ℝ) * w := by positivity
        have h8 : 0 ≤ (F.n₀ : ℝ) * XM (2 * H) l := by positivity
        rw [abs_le]; constructor <;> linarith
      have h7 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h6 hα.le) hρ.le
      have h8 : 0 ≤ l ^ F.n₀ * w := by positivity
      have h9 : l ^ F.n₀ * (m + F.n₀ * w + F.n₀ * XM (2 * H) l + XM (2 * H) l / (1 - l)) / F.α * F.ρ
          = l ^ F.n₀ * ((m + F.n₀ * w + F.n₀ * XM (2 * H) l + XM (2 * H) l / (1 - l)) * F.ρ / F.α) := by ring
      rw [h9] at h7
      linarith)
  exact ⟨f, x, hfB, hfc, hmem x hx.le, hx0, hx1⟩

/-- **Position.** The double zeros of the series with the prefix, seen from `l`. -/
theorem locate {f : ℕ → ℤ} {x : ℝ} (hf : F.Dz f x) (hP : Bdd H F.P) (hP0 : ∀ j, F.n₀ < j → F.P j = H)
    (hlI : l ∈ Icc F.α F.τ) (hn : 1 ≤ F.n₀) (hw : rval F.P l = l ^ F.n₀ * w)
    (hm : rder F.P l = l ^ F.n₀ * (m + F.n₀ * w)) (hw0 : 0 ≤ w) (hm0 : 0 ≤ m)
    (he : F.m₁ / (F.α * F.m₀ ^ 2) *
      (F.n₀ * (XM (2 * H) F.τ / (1 - F.τ) + m + F.n₀ * w) ^ 2 * l ^ F.n₀) ≤ F.err) :
    ∃ ω k : ℝ, 0 ≤ ω ∧ ω ≤ F.err ∧ F.n₀ * ω ≤ F.err ∧ F.m₀ ≤ k ∧ k ≤ F.m₁ ∧
      W (dig H f F.n₀) l = w - ω ∧ M (dig H f F.n₀) l = m + k * (x - l) / l ^ F.n₀ + F.n₀ * ω := by
  have h0 := pos hlI
  have h1 := lt_one hlI
  have hτ1 := F.hτ
  have hmp := F.hm
  have hα := F.hα
  have hm1 := m₁_pos hlI hf.bdd hf.pre
  have hpw := pow_pos h0 F.n₀
  have hN : (1 : ℝ) ≤ F.n₀ := by exact_mod_cast hn
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have ed : dig H F.P F.n₀ = fun _ => 0 := by
    funext j; simp only [dig]; rw [hP0 _ (by omega), sub_self]
  have hdf := dig_dig hf.bdd F.n₀
  set Wf := W (dig H f F.n₀) l with hWf
  set Mf := M (dig H f F.n₀) l with hMf
  have hWf0 : 0 ≤ Wf := W_nonneg hdf h0
  have v1 : rval f l = l ^ F.n₀ * (w - Wf) := by
    have h4 := rval_diff hP hf.bdd (i := F.n₀) (fun j hj => hf.pre j hj.le) h0 h1
    rw [ed, W_zero, hf.pre _ le_rfl, hw, ← hWf] at h4
    push_cast at h4; linarith
  have v2 : rder f l = l ^ F.n₀ * (m + F.n₀ * w - F.n₀ * Wf - Mf) := by
    have h4 := rder_diff hP hf.bdd (i := F.n₀) (fun j hj => hf.pre j hj.le) h0 h1
    rw [ed, W_zero, M_zero, hf.pre _ le_rfl, hm, ← hWf, ← hMf] at h4
    push_cast at h4; linarith
  obtain ⟨k, hk0, hk1, hk⟩ := rder_mvt hf.bdd hf.pre hf.mem hlI
  rw [hf.der, sub_zero, v2] at hk
  set ω := w - Wf with hω
  have hω0 : 0 ≤ ω := by
    have := hf.rval_nonneg hlI
    rw [v1] at this
    exact nonneg_of_mul_nonneg_right this hpw
  have hM : Mf = m + k * (x - l) / l ^ F.n₀ + F.n₀ * ω := by
    rw [hω]; field_simp; linarith
  -- the distance
  have hX0 : 0 ≤ XM (2 * H) F.τ := (XM_nonneg hdf h0 h1).trans (XM_mono hB hlI.2 hτ1)
  have hMf0 : 0 ≤ Mf := M_nonneg hdf h0
  have hMf1 : Mf ≤ XM (2 * H) F.τ / (1 - F.τ) := (M_le hdf h0 h1).trans
    (div_le_div₀ hX0 (XM_mono hB hlI.2 hτ1) (by linarith) (by linarith [hlI.2]))
  set Y := XM (2 * H) F.τ / (1 - F.τ) with hY
  have hY0 : 0 ≤ Y := hMf0.trans hMf1
  have hR0 : 0 ≤ Y + m + F.n₀ * w := by positivity
  have hdist : |x - l| ≤ l ^ F.n₀ * ((Y + m + F.n₀ * w) / F.m₀) := by
    have h2 : k * |x - l| / l ^ F.n₀ = |Mf - m - F.n₀ * ω| := by
      have h3 : Mf - m - F.n₀ * ω = k * (x - l) / l ^ F.n₀ := by rw [hM]; ring
      rw [h3, abs_div, abs_mul, abs_of_pos (hmp.trans_le hk0), abs_of_pos hpw]
    have h3 : |Mf - m - F.n₀ * ω| ≤ Y + m + F.n₀ * w := by
      have h4 : (F.n₀ : ℝ) * ω ≤ F.n₀ * w := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h5 : 0 ≤ (F.n₀ : ℝ) * ω := by positivity
      rw [abs_le]
      constructor <;> linarith
    rw [← h2, div_le_iff₀ hpw] at h3
    have h6 : F.m₀ * |x - l| ≤ (Y + m + F.n₀ * w) * l ^ F.n₀ :=
      (mul_le_mul_of_nonneg_right hk0 (abs_nonneg _)).trans h3
    rw [← mul_div_assoc, le_div_iff₀ hmp]
    linarith
  have hωi : (F.n₀ : ℝ) * ω ≤ F.err := by
    have h2 := (hf.rval_bounds hlI).2
    rw [v1] at h2
    have h3 : (l - x) ^ 2 ≤ (l ^ F.n₀ * ((Y + m + F.n₀ * w) / F.m₀)) ^ 2 := by
      rw [← sq_abs, abs_sub_comm]
      exact pow_le_pow_left₀ (abs_nonneg _) hdist 2
    have h4 : l ^ F.n₀ * ω ≤ l ^ F.n₀ * (F.m₁ / F.α * (l ^ F.n₀ * ((Y + m + F.n₀ * w) / F.m₀) ^ 2)) := by
      refine h2.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_))
      ring
    have h5 := le_of_mul_le_mul_left h4 hpw
    refine le_trans ?_ he
    calc (F.n₀ : ℝ) * ω ≤ F.n₀ * (F.m₁ / F.α * (l ^ F.n₀ * ((Y + m + F.n₀ * w) / F.m₀) ^ 2)) :=
          mul_le_mul_of_nonneg_left h5 (by linarith)
      _ = _ := by field_ring
  exact ⟨ω, k, hω0, le_trans (by nlinarith) hωi, hωi, hk0, hk1, by rw [hω]; ring, hM⟩

end Frame

/-! ### The prefix given by a list of digits -/

/-- The series with the first digits `ps`; all later coefficients are `H`. -/
def pre (H : ℕ) (ps : List ℕ) : ℕ → ℤ
  | 0 => 1
  | j + 1 => H - (ps.getD j 0 : ℤ)

theorem pre_bdd (hH : 1 ≤ H) {ps : List ℕ} (h : ∀ d ∈ ps, d ≤ 2 * H) : Bdd H (pre H ps) := fun j => by
  cases j with
  | zero => simpa [pre] using hH
  | succ j =>
    have h1 : ps.getD j 0 ≤ 2 * H := by
      rw [List.getD_eq_getElem?_getD]
      cases h2 : ps[j]? with
      | none => simp
      | some d => simpa using h d (List.mem_of_getElem? h2)
    simp only [pre]
    rw [abs_le]; constructor <;> omega

theorem pre_of_lt {ps : List ℕ} {j : ℕ} (h : ps.length < j) : pre H ps j = H := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [pre]
  rw [List.getD_eq_default _ _ (by omega)]; simp

theorem starts_pre {ps : List ℕ} {b : ℕ → ℤ} (h0 : b 0 = 1) (h : Starts (dig H b 0) ps) :
    ∀ j ≤ ps.length, b j = pre H ps j := fun j hj => by
  cases j with
  | zero => simpa [pre] using h0
  | succ j =>
    have h1 := starts_iff.1 h j (by omega)
    simp only [dig, Nat.add_zero] at h1
    simp only [pre]
    rw [List.getD_eq_getElem _ _ (by omega : j < ps.length)]
    omega

end

end Pronic.Gaps
