import Gaps.Move

/-!
# Infinitely many gaps

A tip with a usable pattern starts an infinite sequence of moves, or infinitely many patterns at the last
tip give gaps that accumulate there. In both cases infinitely many double zeros have a gap to their left.
Therefore `𝒟_h`, its complement in `(0,1)` and `Δ_h` have infinitely many connected components.
-/

open Filter Topology Set
open Pronic.Cascade

namespace Pronic.Gaps

noncomputable section

variable {H : ℕ}

/-- The points of `𝒟_h ∩ Δ_h` that are the right end of a gap of `𝒟_h`. -/
def Edge (H : ℕ) : Set ℝ := {x | x ∈ Spec.D H ∧ x ∈ Spec.Delta H ∧
  ∃ L, 0 < L ∧ L < x ∧ ∀ y ∈ Spec.D H, L ≤ y → x ≤ y}

theorem Edge.lt_left {x x' L : ℝ} (hx : x ∈ Edge H) (h : x < x') (hL : ∀ y ∈ Spec.D H, L ≤ y → x' ≤ y) :
    x < L := by
  by_contra hcon
  exact absurd (hL x hx.1 (not_lt.1 hcon)) (not_le.2 h)

/-- Different edges lie in different components of any set between the edges and `𝒟_h`. -/
theorem Edge.injOn {S : Set ℝ} (hS : ∀ y ∈ S, 0 < y → y ∈ Spec.D H) (hE : Edge H ⊆ S) :
    InjOn (fun x => connectedComponentIn S x) (Edge H) := by
  have key : ∀ x ∈ Edge H, ∀ x' ∈ Edge H, x < x' →
      connectedComponentIn S x ≠ connectedComponentIn S x' := by
    intro x hx x' hx' h heq
    obtain ⟨L, hL0, hL1, hL2⟩ := hx'.2.2
    have h1 := Edge.lt_left hx h hL2
    have h2 : x ∈ connectedComponentIn S x' := heq ▸ mem_connectedComponentIn (hE hx)
    have h3 := (isPreconnected_connectedComponentIn (F := S) (x := x')).ordConnected.out h2
      (mem_connectedComponentIn (hE hx')) ⟨h1.le, hL1.le⟩
    have h4 := hS L (connectedComponentIn_subset S x' h3) hL0
    exact absurd (hL2 L h4 le_rfl) (not_le.2 hL1)
  intro x hx x' hx' h
  rcases lt_trichotomy x x' with h1 | h1 | h1
  · exact absurd h (key x hx x' hx' h1)
  · exact h1
  · exact absurd h.symm (key x' hx' x hx h1)

theorem infinite_components {S : Set ℝ} (hS : ∀ y ∈ S, 0 < y → y ∈ Spec.D H) (hE : Edge H ⊆ S)
    (h : (Edge H).Infinite) : Spec.InfinitelyManyComponentsR S :=
  infinite_of_injOn_mapsTo (Edge.injOn hS hE) (fun x hx => ⟨x, hE hx, rfl⟩) h

/-- Infinitely many edges give infinitely many components. -/
theorem split_of_edges (hH : 1 ≤ H) (h : (Edge H).Infinite) : Spec.RealTracesSplit H := by
  refine ⟨infinite_components (fun y hy _ => hy) (fun x hx => hx.1) h, ?_,
    infinite_components (fun y hy h0 => Delta_subset hH hy h0) (fun x hx => hx.2.1) h⟩
  -- the complement
  have hc : ∀ x : ℝ, ∃ L, x ∈ Edge H → 0 < L ∧ L < x ∧ ∀ y ∈ Spec.D H, L ≤ y → x ≤ y := fun x => by
    by_cases hx : x ∈ Edge H
    · obtain ⟨L, hL⟩ := hx.2.2
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose f hf using hc
  have hmem : ∀ x ∈ Edge H, f x ∈ Ioo (0 : ℝ) 1 \ Spec.D H := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hf x hx
    exact ⟨⟨h1, h2.trans hx.1.2.1⟩, fun h4 => absurd (h3 _ h4 le_rfl) (not_le.2 h2)⟩
  have key : ∀ x ∈ Edge H, ∀ x' ∈ Edge H, x < x' →
      connectedComponentIn (Ioo (0 : ℝ) 1 \ Spec.D H) (f x) ≠
        connectedComponentIn (Ioo (0 : ℝ) 1 \ Spec.D H) (f x') := by
    intro x hx x' hx' h heq
    have h1 := Edge.lt_left hx h (hf x' hx').2.2
    have h2 : f x ∈ connectedComponentIn (Ioo (0 : ℝ) 1 \ Spec.D H) (f x') :=
      heq ▸ mem_connectedComponentIn (hmem x hx)
    have h3 := (isPreconnected_connectedComponentIn (F := Ioo (0 : ℝ) 1 \ Spec.D H)
      (x := f x')).ordConnected.out h2 (mem_connectedComponentIn (hmem x' hx'))
      ⟨(hf x hx).2.1.le, h1.le⟩
    exact (connectedComponentIn_subset _ _ h3).2 hx.1
  refine infinite_of_injOn_mapsTo (f := fun x => connectedComponentIn (Ioo (0 : ℝ) 1 \ Spec.D H) (f x))
    (s := Edge H) ?_ (fun x hx => ⟨f x, hmem x hx, rfl⟩) h
  intro x hx x' hx' h
  rcases lt_trichotomy x x' with h1 | h1 | h1
  · exact absurd h (key x hx x' hx' h1)
  · exact h1
  · exact absurd h.symm (key x' hx' x hx h1)

namespace Data

open Pronic.Gaps.Frame

variable {F : Data H} {a : ℕ → ℤ} {n : ℕ} {v L R : ℝ}

/-- The digits of a tip are not eventually equal to `2H`. -/
theorem Tip.digits_lt (T : F.Tip a n v L R) (m : ℕ) : ∃ j, m ≤ j ∧ -(H : ℤ) < a j := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hv := T.mem
  have hv3 := (mem_big hv).2.2
  have h0 := pos hv3
  have h1 := lt_one hv3
  have hB : (0 : ℤ) ≤ 2 * H := by positivity
  set k := max m (n + 1) with hk
  have h2 : dig H a k = fun _ => 2 * (H : ℤ) := by
    funext j
    have h3 := hcon (j + k + 1) (by have := le_max_left m (n + 1); omega)
    have h4 := (abs_le.1 (T.dz.bdd (j + k + 1))).1
    simp only [dig]; omega
  have h3 := T.tail k (by have := le_max_right m (n + 1); omega)
  have h4 : W (dig H a k) v = XM (2 * H) v := by
    have h5 := W_append (s := v) (B := 2 * H) hB (e := fun _ => 0) (e' := dig H a k) (L := 0)
      (fun _ => ⟨le_rfl, hB⟩) (fun _ _ => rfl) (fun j hj => absurd hj (by omega)) (fun j _ => by rw [h2]) h0 h1
    rw [h5, W_zero]; ring
  rw [h4] at h3
  linarith [XM_mono hB hv.1 h1, F.hδ3]

theorem Tip.edge (T : F.Tip a n v L R) : v ∈ Edge H := by
  obtain ⟨hv1, hv2, hv3⟩ := mem_big T.mem
  have hρ := F.hρ
  refine ⟨T.dz.mem_D, T.dz.mem_Delta (by linarith) (by linarith) T.digits_lt, L, F.hα.trans_le T.Lα, T.Lv,
    fun y hy hLy => ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨h0, h1, b, hb, hb0, hQ⟩ := (mem_D_iff F.hH).1 hy
  obtain ⟨h2, h3⟩ := (Q_ofReal h0.ne').1 hQ
  have hyR : y ≤ R := hcon.le.trans T.vR.le
  exact absurd (T.min b y (T.dz_of hb hb0 h2 h3 hLy hyR) (T.free b y hb hb0 h2 h3 hLy hyR)) (not_le.2 hcon)

/-- The edges in `[l, r']` that belong to a series with the prefix of the frame. -/
def Ends (F : Data H) : Set ℝ := {v | v ∈ Edge H ∧ v ∈ Icc F.l F.r' ∧ ∃ a, F.Dz a v}

theorem Tip.ends (T : F.Tip a n v L R) : v ∈ F.Ends := ⟨T.edge, T.mem, a, T.dz⟩

/-- **Infinitely many gaps.** One tip with a usable pattern is enough. -/
theorem infinite_ends (h : ∃ a n v L R s, F.Tip a n v L R ∧ F.lev ≤ s ∧ F.Pat (dig H a n) s) :
    F.Ends.Infinite := by
  by_contra hcon
  have hfin : F.Ends.Finite := not_infinite.1 hcon
  set U : Set ℝ := {v | ∃ a n L R s, F.Tip a n v L R ∧ F.lev ≤ s ∧ F.Pat (dig H a n) s} with hU
  have hUE : U ⊆ F.Ends := fun v ⟨a, n, L, R, s, T, _⟩ => T.ends
  obtain ⟨a₀, n₀, v₀, L₀, R₀, s₀, h₀⟩ := h
  obtain ⟨v, ⟨a, n, L, R, s, T, hs, hP⟩, hmax⟩ := exists_max_image U id (hfin.subset hUE)
    ⟨v₀, a₀, n₀, L₀, R₀, s₀, h₀⟩
  by_cases hlast : ∃ m, ∀ k, m ≤ k → ¬ F.Pat (dig H a n) k
  · -- the last pattern
    obtain ⟨m, hm⟩ := hlast
    obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := exists_max_image {k | F.lev ≤ k ∧ F.Pat (dig H a n) k} id
      ((finite_lt_nat m).subset fun k hk => by
        by_contra h
        exact hm k (not_lt.1 h) hk.2) ⟨s, hs, hP⟩
    obtain ⟨a', v', L', R', ω, T', hvv, -, htl, hω0, hω1, hW⟩ := T.move hk2 hk1
    obtain ⟨k', h1, h2⟩ := F.land v T.mem (dig H a n) (dig H a' (n + k)) k ω (dig_dig T.dz.bdd n)
      (dig_dig T'.dz.bdd (n + k)) T.tl htl hk2 hk1 (fun j hj hPj => by
        exact absurd (hk3 j ⟨hk1.trans hj.le, hPj⟩) (not_le.2 hj)) hω0 hω1 hW
    exact absurd (hmax v' ⟨a', n + k, L', R', k', T', h1, h2⟩) (not_le.2 hvv)
  · -- infinitely many patterns
    simp only [not_exists, not_forall, not_not] at hlast
    have hv3 := (mem_big T.mem).2.2
    have h0 := pos hv3
    have h1 := lt_one hv3
    obtain ⟨_, v₁, _, _, _, T₁, hv₁, -⟩ := T.move hP hs
    obtain ⟨m, ⟨hm1, hm2⟩, hm3⟩ := exists_min_image (F.Ends ∩ Ioi v) id (hfin.inter_of_left _)
      ⟨v₁, T₁.ends, hv₁⟩
    have hm2' : v < m := hm2
    have hC : 0 < |F.Lmax / F.m₀| + 1 := by positivity
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hm2') hC) h1
    obtain ⟨k, hk, hPk⟩ := hlast (max N F.lev)
    obtain ⟨a', v', L', R', ω, T', hvv, hd, -⟩ := T.move hPk ((le_max_right _ _).trans hk)
    have h2 := hm3 v' ⟨T'.ends, hvv⟩
    have h3 : v ^ (n + k) ≤ v ^ N := pow_le_pow_of_le_one h0.le h1.le
      (by have := (le_max_left N F.lev).trans hk; omega)
    have h4 : v ^ (n + k) * (F.Lmax / F.m₀) ≤ v ^ N * (|F.Lmax / F.m₀| + 1) :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity)).trans
        (mul_le_mul_of_nonneg_right h3 hC.le)
    rw [lt_div_iff₀ hC] at hN
    have h5 : m ≤ v' := h2
    linarith

theorem infinite_edges (h : ∃ a n v L R s, F.Tip a n v L R ∧ F.lev ≤ s ∧ F.Pat (dig H a n) s) :
    (Edge H).Infinite :=
  (infinite_ends h).mono (fun _ (hx : _ ∈ F.Ends) => hx.1 : F.Ends ⊆ Edge H)

/-- The conclusion for a height with a complete set of data. -/
theorem split (F : Data H) (h : ∃ a n v L R s, F.Tip a n v L R ∧ F.lev ≤ s ∧ F.Pat (dig H a n) s) :
    Spec.RealTracesSplit H :=
  split_of_edges F.hH (infinite_edges h)

end Data

end

end Pronic.Gaps
