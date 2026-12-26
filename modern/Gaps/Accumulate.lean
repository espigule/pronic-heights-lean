import Gaps.Iterate
import Pronic.ActiveTraces

/-!
# The accumulation point of the gaps

The gaps accumulate at a point `w`. It is the double zero of a series with infinitely many coefficients
less than `h` and infinitely many coefficients larger than `-h`, because it is not isolated among the double
zeros. Therefore it belongs to the active set `𝒜_h`.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

namespace Frame

variable {F : Frame H}

/-- A limit of other double zeros of series with the prefix is active. -/
theorem accPt_mem_A {Z : Set ℝ} (hZ : ∀ x ∈ Z, ∃ a, F.Dz a x) {w : ℝ} (hw : AccPt w (𝓟 Z)) :
    w ∈ Spec.A H := by
  -- a sequence of double zeros
  have step : ∀ n : ℕ, ∃ (a : ℕ → ℤ) (x : ℝ), F.Dz a x ∧ x ≠ w ∧ |x - w| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := (accPt_iff_nhds.1 hw) _ (Metric.ball_mem_nhds w hn)
    obtain ⟨a, ha⟩ := hZ x hx2
    exact ⟨a, x, ha, hx3, by rwa [Metric.mem_ball, Real.dist_eq] at hx1⟩
  choose a x hd hne hlim using step
  have hx : Tendsto x atTop (𝓝 w) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact (hlim n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hwI : w ∈ Icc F.α F.τ := isClosed_Icc.mem_of_tendsto hx (Eventually.of_forall fun n => (hd n).mem)
  have h0 := pos hwI
  have h1 := lt_one hwI
  -- a limit series
  obtain ⟨c, hcB, φ, hφ, hc⟩ := (isCompact_bdd (H : ℤ)).tendsto_subseq fun n => (hd n).bdd
  have hx' : Tendsto (fun n => ((x (φ n) : ℝ) : ℂ)) atTop (𝓝 (w : ℂ)) :=
    (Complex.continuous_ofReal.tendsto w).comp (hx.comp hφ.tendsto_atTop)
  have hn : ‖(w : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1
  have hbdd : ∀ᶠ n in atTop, Bdd H ((a ∘ φ) n) := Eventually.of_forall fun n => (hd _).bdd
  have hQ : ∀ n, Q (a (φ n)) (x (φ n) : ℂ) := fun n =>
    (Q_ofReal (pos (hd _).mem).ne').2 ⟨(hd _).val, (hd _).der⟩
  have v1 : val c w = 0 := tendsto_nhds_unique (tendsto_val hn hcB hx' hc hbdd)
    (tendsto_const_nhds.congr fun n => ((hQ n).1).symm)
  have v2 : dval c w = 0 := tendsto_nhds_unique (tendsto_dval hn hcB hx' hc hbdd)
    (tendsto_const_nhds.congr fun n => ((hQ n).2).symm)
  obtain ⟨r1, r2⟩ := (Q_ofReal h0.ne').1 ⟨v1, v2⟩
  -- finitely many coefficients agree
  have hag : ∀ N : ℕ, ∃ n, ∀ j < N, a (φ n) j = c j := fun N => by
    have h2 : ∀ j ∈ Finset.range N, ∀ᶠ n in atTop, a (φ n) j = c j := fun j _ => by
      have h3 := (tendsto_pi_nhds.1 hc) j
      exact h3.eventually ((isOpen_discrete ({c j} : Set ℤ)).mem_nhds rfl)
    obtain ⟨n, hn⟩ := ((Finset.eventually_all (Finset.range N)).2 h2).exists
    exact ⟨n, fun j hj => hn j (Finset.mem_range.2 hj)⟩
  have hcP : ∀ j ≤ F.n₀, c j = F.P j := fun j hj => by
    obtain ⟨n, hn⟩ := hag (F.n₀ + 1)
    rw [← hn j (by omega)]; exact (hd _).pre j hj
  have hz : F.Dz c w := ⟨hcB, hcP, hwI, r1, r2⟩
  have hq : ∀ y : ℝ, y ≠ w → 0 < F.m₀ / (2 * F.τ) * (y - w) ^ 2 := fun y hy => by
    have h2 := F.hm
    have h3 := F.τ_pos
    have h4 : 0 < (y - w) ^ 2 := by
      have := sub_ne_zero.2 hy
      positivity
    positivity
  refine Flexible.mem_A F.hH h0 h1 ⟨c, hcB, hz.a0, (Q_ofReal h0.ne').2 ⟨r1, r2⟩, fun N => ?_, fun N => ?_⟩
  · -- infinitely many coefficients less than `H`
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    obtain ⟨n, hn⟩ := hag N
    have h2 : rval (a (φ n)) w ≤ rval c w := rval_mono (hd _).bdd hcB (fun j => by
      rcases Nat.lt_or_ge j N with h | h
      · rw [hn j h]
      · exact ((abs_le.1 ((hd (φ n)).bdd j)).2).trans (hcon j h)) h0 h1
    have h3 := ((hd (φ n)).rval_bounds hwI).1
    have h4 := hq (x (φ n)) (hne _)
    have h5 : (w - x (φ n)) ^ 2 = (x (φ n) - w) ^ 2 := by ring
    rw [h5] at h3
    linarith
  · -- infinitely many coefficients larger than `-H`
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    obtain ⟨n, hn⟩ := hag N
    have hm := (hd (φ n)).mem
    have h2 : rval c (x (φ n)) ≤ rval (a (φ n)) (x (φ n)) := rval_mono hcB (hd _).bdd (fun j => by
      rcases Nat.lt_or_ge j N with h | h
      · rw [hn j h]
      · exact (hcon j h).trans (abs_le.1 ((hd (φ n)).bdd j)).1) (pos hm) (lt_one hm)
    have h3 := (hz.rval_bounds hm).1
    have h4 := hq (x (φ n)) (hne _)
    rw [(hd (φ n)).val] at h2
    linarith

end Frame

end

end Pronic.Gaps
