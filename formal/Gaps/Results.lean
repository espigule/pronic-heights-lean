import Gaps.Height1
import Gaps.Height3
import Gaps.Height4
import Gaps.Height7
import Pronic.MainResults

/-!
# Theorem E and its corollaries

*The closure of the nonreal roots of bounded-height polynomials is connected exactly at pronic heights*,
Section 8. The statements are in `Pronic/Statements.lean`.

| paper | here |
|---|---|
| Theorem E (the heights `1`, `3`, `4` and `7`) | `theorem_E` |
| Theorem D and Theorem E: `𝒟_h`, `(0,1) ∖ 𝒟_h` and `Δ_h` at every nonpronic height | `theorem_D_all` |
| Corollary 1.2 (`𝒟_h` has finitely many components exactly at the pronic heights) | `corollary_1_2_of` |
| Corollary 1.3 (Solomyak's diagonal trace) | `corollary_1_3` |

`corollary_1_2_of` has two hypotheses about the pronic heights, both of which are part of Proposition 3.2 of
the paper; `Review/PronicHeights.lean` of the Lean 4.19 development proves them.
-/

open Set Topology

namespace Pronic.Gaps

/-- **Theorem E** (the heights `1`, `3`, `4` and `7`). Each of the sets `𝒟_h`, `(0,1) ∖ 𝒟_h` and `Δ_h` has
infinitely many connected components. Infinitely many gaps of `𝒟_h`, separated by points of `𝒟_h ∩ Δ_h`,
accumulate at a point of `𝒜_h` within `10⁻⁸⁷` of the least double zero. -/
theorem theorem_E : Spec.TheoremE := by
  rintro h (rfl | rfl | rfl | rfl)
  exacts [⟨Height1.split, Height1.gaps⟩, ⟨Height3.split, Height3.gaps⟩, ⟨Height4.split, Height4.gaps⟩,
    ⟨Height7.split, Height7.gaps⟩]

/-- **Theorems D and E**: at every nonpronic height `h ≥ 1` the sets `𝒟_h`, `(0,1) ∖ 𝒟_h` and `Δ_h` have
infinitely many connected components. For `h = 1` this contains a conjecture of Shmerkin and Solomyak. -/
theorem theorem_D_all : Spec.TheoremD := Cascade.theoremD_of Height1.split Height3.split Height4.split

/-! ### Corollary 1.2 -/

/-- The union of two connected sets has at most two components. -/
theorem finite_components {S A B : Set ℝ} (hS : S = A ∪ B) (hA : IsPreconnected A) (hB : IsPreconnected B) :
    {K | ∃ x ∈ S, K = connectedComponentIn S x}.Finite := by
  have key : ∀ T : Set ℝ, IsPreconnected T → T ⊆ S → ((fun x => connectedComponentIn S x) '' T).Finite := by
    intro T hT hTS
    refine Set.Subsingleton.finite ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact connectedComponentIn_eq (hT.subset_connectedComponentIn hx hTS hy)
  refine ((key A hA (hS ▸ subset_union_left)).union (key B hB (hS ▸ subset_union_right))).subset ?_
  rintro K ⟨x, hx, rfl⟩
  rw [hS] at hx
  rcases hx with h | h
  · exact Or.inl ⟨x, h, rfl⟩
  · exact Or.inr ⟨x, h, rfl⟩

/-- **Corollary 1.2**: the set `𝒟_h` has finitely many components if and only if `h` is pronic. The
hypotheses describe `𝒟_h` at the pronic heights (Proposition 3.2 of the paper). -/
theorem corollary_1_2_of (hP : PronicContinuation) {r : ℝ} (h2 : Spec.D 2 = {1 / 2} ∪ Ico r 1) :
    Spec.CorollaryRealDichotomy := by
  refine fun h hh => ⟨?_, fun hp => (theorem_D_all h hh hp).1⟩
  rintro ⟨q, hq, rfl⟩
  rcases Nat.lt_or_ge q 3 with h3 | h3
  · obtain rfl : q = 2 := by omega
    exact finite_components h2 isPreconnected_singleton isPreconnected_Ico
  · exact finite_components (A := Ico (q : ℝ)⁻¹ 1) (B := ∅) (by rw [union_empty]; exact (D_pronic hP h3).1)
      isPreconnected_Ico isPreconnected_empty

/-! ### Corollary 1.3 -/

theorem mem_diagonalTrace {h : ℕ} {x : ℝ} (h0 : -1 < x) (h1 : x < 1) :
    (x, x) ∈ Spec.DiagonalTrace h ↔ x ∈ Spec.Delta h := by
  have e : Spec.PairLocus h \ {pr | pr.1 = pr.2} = {pr : ℝ × ℝ | pr.1 ≠ pr.2 ∧
      pr.1 ∈ Ioo (-1) 1 ∧ pr.2 ∈ Ioo (-1) 1 ∧
      ∃ a, Spec.Admissible h a ∧ Spec.series a (pr.1 : ℂ) = 0 ∧ Spec.series a (pr.2 : ℂ) = 0} := by
    ext pr
    exact ⟨fun ⟨h2, h3⟩ => ⟨h3, h2⟩, fun ⟨h2, h3⟩ => ⟨h3, h2⟩⟩
  rw [Spec.DiagonalTrace, e]
  exact ⟨fun h2 => ⟨h0, h1, h2.1⟩, fun h2 => ⟨h2.2.2, rfl⟩⟩

/-- **Corollary 1.3** (Solomyak's diagonal trace). Let `𝒩` be the set of pairs `(γ, λ)` in `(-1,1)²` of zeros
of a common power series with constant term `1` and coefficients `-1, 0, 1`. The closure of the pairs in `𝒩`
with `γ ≠ λ` meets the diagonal in a set with infinitely many connected components. -/
theorem corollary_1_3 : Spec.CorollarySolomyak := by
  have hedge : (Edge 1).Infinite := by
    refine ((theorem_E 1 (Or.inl rfl)).2.choose_spec.choose_spec.2.2.2 1 one_pos).mono ?_
    rintro x ⟨h1, h2, -, y, h3, h4, h5⟩
    refine ⟨h1, h2, (y + x) / 2, by linarith, by linarith, fun z hz h6 => ?_⟩
    by_contra h7
    exact Set.disjoint_left.1 h5 ⟨by linarith, not_le.1 h7⟩ hz
  have hmem : ∀ x ∈ Edge 1, (x, x) ∈ Spec.DiagonalTrace 1 := fun x hx =>
    (mem_diagonalTrace (by linarith [hx.1.1]) hx.1.2.1).2 hx.2.1
  have key : ∀ x ∈ Edge 1, ∀ x' ∈ Edge 1, x < x' →
      connectedComponentIn (Spec.DiagonalTrace 1) (x, x) ≠
        connectedComponentIn (Spec.DiagonalTrace 1) (x', x') := by
    intro x hx x' hx' h heq
    obtain ⟨L, hL0, hL1, hL2⟩ := hx'.2.2
    have h1 := Edge.lt_left hx h hL2
    have h2 : (x, x) ∈ connectedComponentIn (Spec.DiagonalTrace 1) (x', x') :=
      heq ▸ mem_connectedComponentIn (hmem x hx)
    have hconn : IsPreconnected (Prod.fst '' connectedComponentIn (Spec.DiagonalTrace 1) (x', x')) :=
      isPreconnected_connectedComponentIn.image _ continuous_fst.continuousOn
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hconn.ordConnected.out ⟨_, h2, rfl⟩
      ⟨_, mem_connectedComponentIn (hmem x' hx'), rfl⟩ ⟨h1.le, hL1.le⟩
    have h3 := connectedComponentIn_subset _ _ hab
    obtain rfl : a = b := h3.2
    have h4 : a ∈ Spec.Delta 1 := (mem_diagonalTrace (by linarith) (hL1.trans hx'.1.2.1)).1 h3
    exact absurd (hL2 a (Cascade.Delta_subset le_rfl h4 hL0) le_rfl) (not_le.2 hL1)
  refine infinite_of_injOn_mapsTo (f := fun x : ℝ => connectedComponentIn (Spec.DiagonalTrace 1) (x, x))
    (s := Edge 1) ?_ (fun x hx => ⟨(x, x), hmem x hx, rfl⟩) hedge
  intro x hx x' hx' h
  rcases lt_trichotomy x x' with h1 | h1 | h1
  · exact absurd h (key x hx x' hx' h1)
  · exact h1
  · exact absurd h.symm (key x' hx' x hx h1)

end Pronic.Gaps
