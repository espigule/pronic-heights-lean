import Gaps.Split
import Gaps.Accumulate

/-!
# The least double zero, and the gaps next to it

`Checks.least`: the first tip is the least double zero of all. `Checks.gaps`: the gaps of
`Data.infinite_ends` accumulate at a point of `𝒜_h` next to it.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

/-- The value and the derivative at `l` of a series with a double zero at `x ≤ l`. -/
theorem small_values_left {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {l x ζ τ : ℝ} (hx0 : 0 < l - ζ) (hlx : l - ζ ≤ x)
    (hxl : x ≤ l) (hlτ : l ≤ τ) (hτ : τ < 1) (h0 : rval c x = 0) (h1 : rder c x = 0) :
    |rder c l| ≤ 2 * B / (1 - τ) ^ 3 * ζ ∧ |rval c l| ≤ 2 * B / (1 - τ) ^ 3 * ζ / (l - ζ) * ζ := by
  have hB : (0 : ℝ) ≤ B := (abs_nonneg _).trans (abs_coeff_le hc 0)
  have hx : 0 < x := hx0.trans_le hlx
  have hC : 0 ≤ 2 * (B : ℝ) / (1 - τ) ^ 3 := by
    have : 0 < 1 - τ := by linarith
    positivity
  have hder : ∀ y ∈ Icc x l, |rder c y| ≤ 2 * B / (1 - τ) ^ 3 * ζ := fun y hy => by
    have h2 := rder_lip hc (hx.trans_le hy.1) hx (hy.2.trans hlτ) (hxl.trans hlτ) hτ
    rw [h1, sub_zero] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  refine ⟨hder l ⟨hxl, le_rfl⟩, ?_⟩
  have hζ : 0 ≤ ζ := by linarith
  have h2 : ‖rval c l - rval c x‖ ≤ 2 * B / (1 - τ) ^ 3 * ζ / (l - ζ) * ‖l - x‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc x l) (f' := fun y => rder c y / y)
      (fun y hy => (hasDerivAt_rval hc (hx.trans_le hy.1)
        (hy.2.trans_lt (hlτ.trans_lt hτ))).hasDerivWithinAt) (fun y hy => ?_) (convex_Icc x l)
      ⟨le_rfl, hxl⟩ ⟨hxl, le_rfl⟩
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hx.trans_le hy.1)]
    exact div_le_div₀ (mul_nonneg hC hζ) (hder y hy) hx0 (hlx.trans hy.1)
  rw [h0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hC hζ) hx0.le))
  rw [abs_le]; constructor <;> linarith

/-- Every neighbourhood of an accumulation point contains infinitely many points of the set. -/
theorem infinite_near {Z : Set ℝ} {w : ℝ} (h : AccPt w (𝓟 Z)) {δ : ℝ} (hδ : 0 < δ) :
    {x | x ∈ Z ∧ |x - w| < δ}.Infinite := by
  intro hfin
  have hfin' : ({x | x ∈ Z ∧ |x - w| < δ} \ {w}).Finite := hfin.subset fun _ h => h.1
  have hU : Metric.ball w δ ∩ ({x | x ∈ Z ∧ |x - w| < δ} \ {w})ᶜ ∈ 𝓝 w :=
    inter_mem (Metric.ball_mem_nhds w hδ) (hfin'.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (accPt_iff_nhds.1 h) _ hU
  have h1 := hx1.1
  rw [Metric.mem_ball, Real.dist_eq] at h1
  exact hx1.2 ⟨⟨hx2, h1⟩, hx3⟩

namespace Checks

variable (C : Checks H)

/-- **The least double zero.** The first tip is smaller than all other double zeros. -/
theorem least {a : ℕ → ℤ} {v : ℝ} (T : C.data.Tip a C.data.n₀ v C.data.l C.data.r) :
    IsLeast (Spec.D H) v := by
  refine ⟨T.dz.mem_D, fun x hx => ?_⟩
  obtain ⟨h0, h1, b, hb, hb0, hQ⟩ := (mem_D_iff C.hH).1 hx
  obtain ⟨hz, hd⟩ := (Q_ofReal h0.ne').1 hQ
  obtain ⟨hl0, hl1⟩ := C.l_mem
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  rcases le_total x C.l with hcon | hcon
  swap
  · -- above `l`
    rcases le_total x C.data.r with h | h
    · exact T.min b x (T.dz_of hb hb0 hz hd hcon h) (T.free b x hb hb0 hz hd hcon h)
    · exact T.vR.le.trans h
  exfalso
  rcases le_total x (C.l - C.ζ) with hfar | hnear
  · -- far from `l`
    have hU : (0 : ℝ) < C.Nt.U := by exact_mod_cast C.tU
    refine Num.cover_sound C.tB C.tcov ?_ ((mul_le_mul_of_nonneg_right hfar hU.le).trans C.tend) C.tne hb hb0
      hz hd
    by_contra hs
    rw [not_le] at hs
    -- below the first point the weight is larger than the moment
    obtain ⟨e1, e2⟩ := weight_zero hb hb0 h0 h1
    have h2 := W_le_M (dig_dig hb 0) h0 h1
    rw [e1, e2, hz, hd, sub_zero, sub_zero] at h2
    have h1x : 0 < 1 - x := by linarith
    rw [le_div_iff₀ (by positivity)] at h2
    have h3 : (1 + H * x / (1 - x)) * (1 - x) ^ 2 = (1 - x) ^ 2 + H * x * (1 - x) := by field_ring
    rw [h3] at h2
    have h4 : (1 - x) * (1 - x) ≤ H * (x * x) := by nlinarith
    have hsU : (C.s₀ : ℝ) < C.Nt.U := by exact_mod_cast C.ts'
    have h5 : (H : ℝ) * (C.s₀ * C.s₀) ≤ (C.Nt.U - C.s₀) * (C.Nt.U - C.s₀) := by
      have h6 : ((H * (C.s₀ * C.s₀) : ℕ) : ℝ) ≤ (((C.Nt.U - C.s₀) * (C.Nt.U - C.s₀) : ℕ) : ℝ) := by
        exact_mod_cast C.ts
      push_cast [Nat.cast_sub C.ts'.le] at h6
      exact h6
    have h6 : 0 < x * C.Nt.U := mul_pos h0 hU
    have h7 : (x * C.Nt.U) * (x * C.Nt.U) < C.s₀ * C.s₀ := mul_self_lt_mul_self h6.le hs
    have h8 : ((C.Nt.U : ℝ) - C.s₀) * (C.Nt.U - C.s₀) < (C.Nt.U - x * C.Nt.U) * (C.Nt.U - x * C.Nt.U) :=
      mul_self_lt_mul_self (by linarith) (by linarith)
    have h9 : ((C.Nt.U : ℝ) - x * C.Nt.U) * (C.Nt.U - x * C.Nt.U) ≤ H * ((x * C.Nt.U) * (x * C.Nt.U)) := by
      have := mul_le_mul_of_nonneg_right h4 (mul_self_nonneg (C.Nt.U : ℝ))
      nlinarith
    have h10 := mul_le_mul_of_nonneg_left h7.le hH0
    linarith
  · -- close to `l`
    have hU := C.Us_pos
    have hk := C.oks
    have hlτ : C.l ≤ C.τ := by
      have h2 := C.hr
      have h3 := C.data.r_le
      have h4 : C.r ≤ C.r' := h3
      linarith [C.hlr, C.hρ]
    obtain ⟨s1, s2⟩ := small_values_left hb C.hlζ hnear hcon hlτ C.hτ1 hz hd
    obtain ⟨e1, e2⟩ := weight_zero hb hb0 hl0 hl1
    push_cast at s1 s2
    have s1' := abs_le.1 (s1.trans C.he₁)
    have s2' : |rval b C.l| ≤ C.e₂ := s2.trans (le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right C.he₁ C.hlζ.le) C.hζ) C.he₂)
    have s2'' := abs_le.1 s2'
    -- the first digits
    have hst : Starts (dig H b 0) C.ps₀ := by
      refine hk.run_sound (C.dig_s.1 (dig_dig hb 0)) ⟨?_, ?_, ?_, ?_⟩ C.brun
      · rw [e1]; exact C.hc1.trans (mul_le_mul_of_nonneg_left (by linarith [s2''.2]) hU.le)
      · rw [e1]; exact (mul_le_mul_of_nonneg_left (by linarith [s2''.1]) hU.le).trans C.hc2
      · rw [e2]; exact C.hd1.trans (mul_le_mul_of_nonneg_left (by linarith [s1'.2]) hU.le)
      · rw [e2]; exact (mul_le_mul_of_nonneg_left (by linarith [s1'.1]) hU.le).trans C.hd2
    -- the second derivative
    have hmd : (0 : ℝ) < C.m0b / C.mdb := by
      have h := C.bk
      simp only [Num.kOk, Bool.and_eq_true, Nat.blt_eq] at h
      have h2 : (0 : ℝ) < C.mdb := by exact_mod_cast h.1.1.1.1
      have h3 : (0 : ℝ) < C.m0b := by exact_mod_cast C.hm0b
      positivity
    have hK : ∀ s ∈ Icc (C.l - C.ζ) C.l, (C.m0b / C.mdb : ℝ) ≤ K b s := fun s hs => by
      have hUb : (0 : ℝ) ≤ C.Nb.U := Nat.cast_nonneg _
      have h2 : C.Nb.Ok 0 0 s := Num.ok_of_valid C.bv
        (C.bt1.trans (mul_le_mul_of_nonneg_right hs.1 hUb)) ((mul_le_mul_of_nonneg_right hs.2 hUb).trans C.bt2)
        (by simp) (by simp)
      exact (h2.kOk_sound C.bB C.bk hb hst).1
    -- the weight and the moment at `l`
    have w0 : Wt H b C.l 0 = 1 + H * C.l / (1 - C.l) := by
      rw [Wt, e1, pow_zero, div_one]; ring
    have m0 : Mt H b C.l 0 = H * C.l / (1 - C.l) ^ 2 := by
      rw [Mt, e2, pow_zero, div_one]; push_cast; ring
    obtain ⟨X1, X2, Y1, Y2, h2, h3, h4, h5, h6⟩ := hk.runP_sound hb (k := 0) hst
      (by rw [w0]; exact C.ha1) (by rw [w0]; exact C.ha2) (by rw [m0]; exact C.hb1) (by rw [m0]; exact C.hb2)
      C.blow
    rw [Nat.zero_add] at h3 h4 h5 h6
    have hlen : C.ps₀.length + C.ps₁.length = C.n₀ := by
      rw [← C.hn, C.hps₀, List.length_append]
    have key : ∀ k ≤ C.n₀, C.Ns.U * Mt H b C.l k ≤ C.Cb → _ := fun k hk hCk =>
      below_state (C := C.Cb / C.Ns.U) hb C.hlζ hl1 hnear hcon hmd.le hK hz hd C.hnζ le_rfl hk
        (by rw [le_div_iff₀ hU]; linarith)
    obtain ⟨r1, r2⟩ := hk.low_sound hb C.sB C.hgb (n := C.n₀) (fun k hk hCk => (key k hk hCk).1) hlen h3 h4
      h5 h6 h2
    -- all digits of the first tip, and the distance
    have hst' : Starts (dig H b 0) C.ps := by
      rw [C.hps₀, Starts.append]
      refine ⟨hst, ?_⟩
      rw [S_dig, Nat.zero_add]; exact r1
    have hdist := (key C.n₀ le_rfl r2).2.trans C.hmρ
    have hxα : C.α ≤ x := by
      have := le_of_mul_le_mul_left hdist hmd
      linarith
    have hDz : C.data.Dz b x := ⟨hb, fun j hj => starts_pre hb0 hst' j (by rw [C.hn]; exact hj),
      ⟨hxα, hcon.trans hlτ⟩, hz, hd⟩
    have hv := T.min b x hDz fun j hj => (hDz.pre j hj).trans (T.dz.pre j hj).symm
    have hv2 : C.l < v := T.Lv
    linarith

/-- **The least double zero, and the gaps next to it.** -/
theorem gaps {ε : ℝ} (hε : C.r' - C.l < ε) : Spec.GapsNearMin H ε := by
  obtain ⟨a, v, s, T, hs, hP⟩ := C.init.tip
  have hends := Data.infinite_ends ⟨a, C.data.n₀, v, C.data.l, C.data.r, s, T, hs, hP⟩
  have hsub : C.data.Ends ⊆ Icc C.data.l C.data.r' := fun x hx => hx.2.1
  obtain ⟨w, hw, hacc⟩ := hends.exists_accPt_of_subset_isCompact isCompact_Icc hsub
  have hwA := Frame.accPt_mem_A (F := C.data.toFrame) (fun x (hx : x ∈ C.data.Ends) => hx.2.2) hacc
  refine ⟨v, w, C.least T, hwA, ?_, fun δ hδ => ?_⟩
  · -- the distance
    have h1 := T.mem
    have h2 : C.data.r' - C.data.l < ε := hε
    rw [abs_lt]; constructor <;> linarith [hw.1, hw.2, h1.1, h1.2]
  · -- infinitely many gaps in every neighbourhood
    refine (infinite_near hacc hδ).mono fun x hx => ?_
    obtain ⟨⟨⟨h1, h2, L, h3, h4, h5⟩, -, -⟩, h6⟩ := hx
    refine ⟨h1, h2, h6, L, h3, h4, Set.disjoint_left.2 fun y hy hyD => ?_⟩
    exact absurd (h5 y hyD hy.1.le) (not_le.2 hy.2)

end Checks

end

end Pronic.Gaps
