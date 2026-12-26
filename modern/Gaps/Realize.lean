import Gaps.Frame

/-!
# Existence of double zeros next to a given one

`Frame.realize`: a series with prescribed digits after the degree `i` and a double zero next to a given one
exists. `Frame.exists_min`: among the double zeros of all series with a given prefix there is a least one.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ} {a b : ℕ → ℤ} {i : ℕ} {s : ℝ}

/-- The weight of a sequence that ends with the constant digit `B`. -/
theorem W_append {B : ℤ} (hB : 0 ≤ B) {e e' : ℕ → ℤ} {L : ℕ} (he : Dig B e) (hz : ∀ j, L ≤ j → e j = 0)
    (h1 : ∀ j < L, e' j = e j) (h2 : ∀ j, L ≤ j → e' j = B) (h0 : 0 < s) (hs : s < 1) :
    W e' s = W e s + s ^ L * XM B s := by
  have he' : Bdd B e' := fun j => by
    by_cases h : j < L
    · rw [h1 j h]; exact he.bdd j
    · rw [h2 j (by omega), abs_of_nonneg hB]
  have h3 := rval_sub_shift he' he.bdd (k := L) (fun j hj => h1 j hj) h0 hs
  have h4 : rval (fun j => e' (j + L) - e (j + L)) s = B / (1 - s) := by
    unfold rval
    have h5 : ∀ j : ℕ, ((e' (j + L) - e (j + L) : ℤ) : ℝ) * s ^ j = B * s ^ j := fun j => by
      rw [h2 _ (by omega), hz _ (by omega), sub_zero]
    simp only [h5]
    rw [tsum_mul_left, tsum_geometric_of_lt_one h0.le hs, div_eq_mul_inv]
  rw [h4] at h3
  have h5 : rval e' s = rval e s + s ^ L * (B / (1 - s)) := by linarith
  rw [W, h5, W, XM]
  ring

namespace Frame

variable {F : Frame H}

theorem one_le_over (hs : s ∈ Icc F.α F.τ) : 1 ≤ 2 * (H : ℝ) * (s / (1 - s)) := by
  refine F.hov.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := lt_one hs
  rw [div_le_div_iff₀ (by linarith [hs.1]) (by linarith)]
  nlinarith [hs.1]

/-- **Realization.** Next to a double zero `v` of `a` there is a double zero of a series that agrees with `a`
below the degree `i`, has the coefficient `a i + c` in the degree `i`, and has the prescribed digits
`e 0, …, e (L-1)` after it, provided that the remaining weight is in the range of the later digits. -/
theorem realize {v : ℝ} (ha : F.Dz a v) (hi : F.n₀ < i) (hl : F.α ≤ v - F.ρ) (hr : v + F.ρ ≤ F.τ)
    {c : ℤ} (hc : |a i + c| ≤ H) {e : ℕ → ℤ} (he : Dig (2 * H) e) {L : ℕ} (hL : ∀ j, L ≤ j → e j = 0)
    (h1 : F.σ ≤ c + W (dig H a i) v - W e v)
    (h2 : c + W (dig H a i) v - W e v < v ^ L * XM (2 * H) v) :
    ∃ b x, F.Dz b x ∧ (∀ j < i, b j = a j) ∧ b i = a i + c ∧ ∀ j < L, dig H b i j = e j := by
  have hρ := F.hρ
  have hτ := F.τ_pos
  have hτ1 := F.hτ
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  have hmem : ∀ s : ℝ, |s - v| ≤ F.ρ → s ∈ Icc F.α F.τ := fun s hs => by
    have := abs_le.1 hs
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  set A : ℕ → ℤ := fun j => if j < i then a j else if j = i then a i + c else H - e (j - i - 1) with hA
  have A1 : ∀ j < i, A j = a j := fun j hj => by simp [hA, hj]
  have A2 : A i = a i + c := by simp [hA]
  have A3 : ∀ j, i < j → A j = H - e (j - i - 1) := fun j hj => by
    simp [hA, not_lt.2 hj.le, hj.ne']
  have hAB : Bdd H A := fun j => by
    rcases lt_trichotomy j i with h | h | h
    · rw [A1 j h]; exact ha.bdd j
    · rw [h, A2]; exact hc
    · rw [A3 j h, abs_le]
      have := he (j - i - 1)
      constructor <;> omega
  have hAe : dig H A i = e := by
    funext j
    simp only [dig]
    rw [A3 _ (by omega), show j + i + 1 - i - 1 = j by omega]; ring
  have hlowB := bdd_low hAB (i + L)
  have hlow1 : ∀ j < i, low H A (i + L) j = a j := fun j hj => by rw [low_of_le (by omega), A1 j hj]
  have hlow2 : low H A (i + L) i = a i + c := by rw [low_of_le (by omega), A2]
  have hlowW : ∀ s : ℝ, 0 < s → s < 1 →
      W (dig H (low H A (i + L)) i) s = W e s + s ^ L * XM (2 * H) s := fun s h0 hs => by
    refine W_append hB he hL (fun j hj => ?_) (fun j hj => ?_) h0 hs
    · rw [← hAe]; simp only [dig]; rw [low_of_le (by omega)]
    · simp only [dig]; rw [low_of_lt (by omega)]; ring
  -- the two extreme completions
  have hup : ∀ s : ℝ, |s - v| ≤ F.ρ → 0 < rval A s := fun s hs => by
    have hs' := hmem s hs
    have h0 := pos hs'
    have h3 := lt_one hs'
    have h4 := rval_diff ha.bdd hAB A1 h0 h3
    rw [A2, hAe] at h4
    have h5 := W_lip (dig_dig ha.bdd i).bdd h0 (pos ha.mem) hs'.2 ha.mem.2 hτ1
    have h6 := W_lip he.bdd h0 (pos ha.mem) hs'.2 ha.mem.2 hτ1
    have h7 : ((2 * H : ℤ) : ℝ) / (1 - F.τ) ^ 2 * |s - v| ≤ 2 * H / (1 - F.τ) ^ 2 * F.ρ := by
      push_cast
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    have h8 := (abs_le.1 (h5.trans h7)).1
    have h9 := (abs_le.1 (h6.trans h7)).2
    have h10 := F.hρ2
    have h11 : 0 < s ^ i * ((a i + c - a i : ℤ) + W (dig H a i) s - W e s) := by
      refine mul_pos (pow_pos h0 i) ?_
      push_cast
      linarith
    linarith [ha.rval_nonneg hs']
  have hv0 := pos ha.mem
  have hv1 := lt_one ha.mem
  have hneg : rval (low H A (i + L)) v < 0 := by
    have h4 := rval_diff ha.bdd hlowB hlow1 hv0 hv1
    rw [hlow2, hlowW v hv0 hv1, ha.val, sub_zero] at h4
    rw [h4]
    refine mul_neg_of_pos_of_neg (pow_pos hv0 i) ?_
    push_cast
    linarith
  have hend : ∀ s : ℝ, |s - v| = F.ρ → 0 < rval (low H A (i + L)) s := fun s hs => by
    have hs' := hmem s hs.le
    have h0 := pos hs'
    have h3 := lt_one hs'
    have h4 := rval_diff ha.bdd hlowB hlow1 h0 h3
    have h5 := (ha.rval_bounds hs').1
    rw [← sq_abs, hs] at h5
    have h6 := W_nonneg (dig_dig ha.bdd i) h0
    have h7 := W_le (dig_dig hlowB i) h0 h3
    have h8 := XM_mono hB hs'.2 hτ1
    have h9 : -(2 * (H : ℝ)) ≤ ((low H A (i + L) i - a i : ℤ) : ℝ) := by
      have h10 := (abs_le.1 (hlowB i)).1
      have h11 := (abs_le.1 (ha.bdd i)).2
      exact_mod_cast (by omega : -(2 * (H : ℤ)) ≤ low H A (i + L) i - a i)
    have h12 : -(2 * (H : ℝ) + XM (2 * H) F.τ) ≤
        (low H A (i + L) i - a i : ℤ) + W (dig H a i) s - W (dig H (low H A (i + L)) i) s := by
      linarith
    have hX : 0 ≤ 2 * (H : ℝ) + XM (2 * H) F.τ := by
      have := (XM_nonneg he h0 h3).trans h8
      positivity
    have h13 : s ^ i ≤ F.τ ^ (F.n₀ + 1) :=
      (pow_le_pow_left₀ h0.le hs'.2 i).trans (pow_le_pow_of_le_one hτ.le hτ1.le hi)
    have h14 := mul_le_mul_of_nonneg_left h12 (pow_nonneg h0.le i)
    have h15 := mul_le_mul_of_nonneg_right h13 hX
    have h16 := F.hρ1
    linarith
  obtain ⟨f, x, hfB, hfc, hx, hx0, hx1⟩ := exists_double F.hH hAB (i + L)
    (fun j hj => by rw [A3 j (by omega), hL _ (by omega), sub_zero]) hρ
    (fun s hs => ⟨pos (hmem s hs), lt_one (hmem s hs)⟩) (fun s hs => one_le_over (hmem s hs)) hup hneg hend
  refine ⟨f, x, ⟨hfB, fun j hj => ?_, hmem x hx.le, hx0, hx1⟩, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [hfc j (by omega), A1 j (by omega), ha.pre j hj]
  · rw [hfc j (by omega), A1 j hj]
  · rw [hfc i (by omega), A2]
  · rw [← hAe]; simp only [dig]; rw [hfc _ (by omega)]

/-! ### The least double zero -/

/-- The double zeros of the series with a given prefix form a compact set. -/
theorem exists_min (p : ℕ → ℤ) (n : ℕ) (h : ∃ b x, F.Dz b x ∧ ∀ j ≤ n, b j = p j) :
    ∃ b x, F.Dz b x ∧ (∀ j ≤ n, b j = p j) ∧
      ∀ b' x', F.Dz b' x' → (∀ j ≤ n, b' j = p j) → x ≤ x' := by
  set T : Set ((ℕ → ℤ) × ℝ) := {q | F.Dz q.1 q.2 ∧ ∀ j ≤ n, q.1 j = p j} with hT
  set U : Set ((ℕ → ℤ) × ℝ) := {c : ℕ → ℤ | Bdd H c} ×ˢ Icc F.α F.τ with hU
  have hUc : IsCompact U := (isCompact_bdd _).prod isCompact_Icc
  have hcont : ∀ {f : ℂ × (ℕ → ℤ) → ℂ}, ContinuousOn f {q | ‖q.1‖ ≤ F.τ ∧ Bdd H q.2} →
      ContinuousOn (fun q : (ℕ → ℤ) × ℝ => f ((q.2 : ℂ), q.1)) U := fun hf => by
    refine hf.comp ((Complex.continuous_ofReal.comp continuous_snd).prodMk continuous_fst).continuousOn ?_
    rintro ⟨c, x⟩ ⟨hc, hx⟩
    refine ⟨?_, hc⟩
    change ‖(x : ℂ)‖ ≤ F.τ
    rw [Complex.norm_real, Real.norm_of_nonneg (pos hx).le]
    exact hx.2
  have e : T = U ∩ ((U ∩ (fun q : (ℕ → ℤ) × ℝ => val q.1 (q.2 : ℂ)) ⁻¹' {0}) ∩
      ((U ∩ (fun q : (ℕ → ℤ) × ℝ => dval q.1 (q.2 : ℂ)) ⁻¹' {0}) ∩
      ((⋂ j, ⋂ (_ : j ≤ F.n₀), {q : (ℕ → ℤ) × ℝ | q.1 j = F.P j}) ∩
        ⋂ j, ⋂ (_ : j ≤ n), {q : (ℕ → ℤ) × ℝ | q.1 j = p j}))) := by
    ext ⟨c, x⟩
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
      have h7 := (Q_ofReal (pos h3).ne').2 ⟨h4, h5⟩
      exact ⟨⟨h1, h3⟩, ⟨⟨h1, h3⟩, h7.1⟩, ⟨⟨h1, h3⟩, h7.2⟩, mem_iInter₂.2 h2, mem_iInter₂.2 h6⟩
    · rintro ⟨⟨h1, h3⟩, ⟨-, h4⟩, ⟨-, h5⟩, h2, h6⟩
      have h7 := (Q_ofReal (pos h3).ne').1 ⟨h4, h5⟩
      exact ⟨⟨h1, mem_iInter₂.1 h2, h3, h7.1, h7.2⟩, mem_iInter₂.1 h6⟩
  have hUcl : IsClosed U := hUc.isClosed
  have hTc : IsCompact T := by
    rw [e]
    refine hUc.inter_right (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · exact (hcont (continuousOn_val H F.τ_pos F.hτ)).preimage_isClosed_of_isClosed hUcl isClosed_singleton
    · exact (hcont (continuousOn_dval H F.τ_pos F.hτ)).preimage_isClosed_of_isClosed hUcl isClosed_singleton
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp continuous_fst) continuous_const
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply j).comp continuous_fst) continuous_const
  obtain ⟨b, x, hb, hb'⟩ := h
  obtain ⟨⟨c, y⟩, ⟨h1, h2⟩, h3⟩ := hTc.exists_isMinOn ⟨(b, x), hb, hb'⟩ continuous_snd.continuousOn
  exact ⟨c, y, h1, h2, fun b' x' h4 h5 => h3 (show (b', x') ∈ T from ⟨h4, h5⟩)⟩

/-! ### Membership in `𝒟_h` and `Δ_h` -/

theorem Dz.a0 {x : ℝ} (ha : F.Dz a x) : a 0 = 1 := by rw [ha.pre 0 (Nat.zero_le _), F.hP]

theorem Dz.mem_D {x : ℝ} (ha : F.Dz a x) : x ∈ Spec.D H :=
  (mem_D_iff F.hH).2 ⟨pos ha.mem, lt_one ha.mem, a, ha.bdd, ha.a0,
    (Q_ofReal (pos ha.mem).ne').2 ⟨ha.val, ha.der⟩⟩

/-- Lowering a far digit splits a double zero into two real zeros. -/
theorem Dz.mem_Delta {x : ℝ} (ha : F.Dz a x) (h1 : F.α < x) (h2 : x < F.τ)
    (hfree : ∀ n, ∃ j, n ≤ j ∧ -(H : ℤ) < a j) : x ∈ Spec.Delta H := by
  have hx0 := pos ha.mem
  have hx1 := lt_one ha.mem
  have hτ := F.τ_pos
  have hm := F.hm
  refine ⟨by linarith, hx1, ?_⟩
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨η, hη0, hηδ, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < δ ∧ F.α ≤ x - η ∧ x + η ≤ F.τ :=
    ⟨min (δ / 2) (min (x - F.α) (F.τ - x)), lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans_lt (by linarith),
      by linarith [(min_le_right (δ / 2) (min (x - F.α) (F.τ - x))).trans (min_le_left _ _)],
      by linarith [(min_le_right (δ / 2) (min (x - F.α) (F.τ - x))).trans (min_le_right _ _)]⟩
  have hq : 0 < F.m₀ / (2 * F.τ) * η ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hq F.hτ
  obtain ⟨j, hj, hj'⟩ := hfree (max n 1)
  have hj1 : n ≤ j := (le_max_left _ _).trans hj
  have hj2 : 1 ≤ j := (le_max_right _ _).trans hj
  have hjτ : F.τ ^ j < F.m₀ / (2 * F.τ) * η ^ 2 := (pow_le_pow_of_le_one hτ.le F.hτ.le hj1).trans_lt hn
  set g : ℕ → ℤ := Function.update a j (a j - 1) with hg
  have g1 : ∀ i, i ≠ j → g i = a i := fun i hi => Function.update_of_ne hi _ _
  have g2 : g j = a j - 1 := Function.update_self _ _ _
  have hgB : Bdd H g := fun i => by
    by_cases h : i = j
    · rw [h, g2, abs_le]
      have := (abs_le.1 (ha.bdd j)).2
      constructor <;> omega
    · rw [g1 i h]; exact ha.bdd i
  have hg0 : g 0 = 1 := by rw [g1 0 (by omega), ha.a0]
  have hval : ∀ s : ℝ, s ∈ Icc F.α F.τ → rval g s = rval a s - s ^ j := fun s hs => by
    have h3 := rval_sub_shift hgB ha.bdd (k := j) (fun i hi => g1 i hi.ne) (pos hs) (lt_one hs)
    have h5 : rval (fun i => g (i + j) - a (i + j)) s = -1 := by
      rw [rval_cons (hgB.sub_shift ha.bdd j) (pos hs) (lt_one hs)]
      have e2 : ∀ i : ℕ, ((g (i + 1 + j) - a (i + 1 + j) : ℤ) : ℝ) * s ^ (i + 1) = 0 := fun i => by
        rw [g1 _ (by omega)]; simp
      simp only [e2, tsum_zero, add_zero, zero_add, g2]
      push_cast; ring
    rw [h5] at h3
    linarith
  have hgx : rval g x < 0 := by
    rw [hval x ha.mem, ha.val]; linarith [pow_pos hx0 j]
  have hgp : ∀ s : ℝ, s ∈ Icc F.α F.τ → (s - x) ^ 2 = η ^ 2 → 0 < rval g s := fun s hs h => by
    have h3 := (ha.rval_bounds hs).1
    rw [h] at h3
    have h4 : s ^ j ≤ F.τ ^ j := pow_le_pow_left₀ (pos hs).le hs.2 j
    rw [hval s hs]; linarith
  have hin : ∀ s ∈ Icc (x - η) (x + η), s ∈ Icc F.α F.τ := fun s hs =>
    ⟨hη1.trans hs.1, hs.2.trans hη2⟩
  have hcont : ContinuousOn (rval g) (Icc (x - η) (x + η)) := fun s hs =>
    (hasDerivAt_rval hgB (pos (hin s hs)) (lt_one (hin s hs))).continuousAt.continuousWithinAt
  obtain ⟨y₁, hy₁, e₁⟩ := intermediate_value_Icc' (by linarith : x - η ≤ x)
    (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
    ⟨hgx.le, (hgp _ (hin _ ⟨le_rfl, by linarith⟩) (by ring)).le⟩
  obtain ⟨y₂, hy₂, e₂⟩ := intermediate_value_Icc (by linarith : x ≤ x + η)
    (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
    ⟨hgx.le, (hgp _ (hin _ ⟨by linarith, le_rfl⟩) (by ring)).le⟩
  have n1 : y₁ < x := lt_of_le_of_ne hy₁.2 (by rintro rfl; linarith)
  have n2 : x < y₂ := lt_of_le_of_ne hy₂.1 (by rintro rfl; linarith)
  have p1 := hin y₁ ⟨hy₁.1, by linarith⟩
  have p2 := hin y₂ ⟨by linarith, hy₂.2⟩
  have hser : ∀ y : ℝ, y ∈ Icc F.α F.τ → rval g y = 0 →
      Spec.series (fun k => g (k + 1)) (y : ℂ) = 0 := fun y h3 h4 => by
    rw [series_eq hgB hg0 (by
      rw [Complex.norm_real, Real.norm_of_nonneg (pos h3).le]; exact lt_one h3),
      val_ofReal, h4, Complex.ofReal_zero]
  refine ⟨(y₁, y₂), ⟨(n1.trans n2).ne, ⟨by simpa using by linarith [pos p1], lt_one p1⟩,
    ⟨by simpa using by linarith [pos p2], lt_one p2⟩, fun k => g (k + 1), fun k => hgB _,
    hser y₁ p1 e₁, hser y₂ p2 e₂⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  exact ⟨⟨by linarith, by linarith [hy₁.1]⟩, ⟨by linarith [hy₂.2], by linarith⟩⟩

end Frame

end

end Pronic.Gaps
