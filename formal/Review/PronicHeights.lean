import Review.ShortVersion
import Pronic.MainResults
import Gaps.Results

/-!
# The theorems of the paper, proved without hypotheses

*The closure of the nonreal roots of bounded-height polynomials is connected exactly at pronic
heights*. The statements are those of `Pronic/Statements.lean`, which uses Mathlib only. This file
joins the parts of the formalization:

* `ArithmeticTopology` (1,191 modules), summarized in `Review/ShortVersion.lean`, proves Theorem A. It
  contains the certificates for the pronic heights, that is, Proposition 3.2 of the paper;
* `Pronic` (19 modules) proves that at every nonpronic height `h ≥ 5` the sets `𝒞_h`, `𝒟_h`, `𝒜_h` and
  `Δ_h` have infinitely many components, and derives Theorem B and Corollary 1.1 from Proposition 3.2;
* `Gaps` (33 modules) proves Theorem E, on the real double zeros at the heights `1`, `3`, `4` and `7`.

| paper | here |
|---|---|
| Proposition 2.4 (`𝒞_h` is the closure of the interior of `𝒵_h` and of its own) | `proposition_2_4` |
| Proposition 3.2 (pronic continuation) | `pronicContinuation` for `q ≥ 3`, `height_two` |
| Proposition 3.3 (connected pronic cores) | `ShortVersion.connected_heights_real_trace`, `ShortVersion.connected_heights_retract` |
| Proposition 3.4 (endpoint activation) | `ShortVersion.thresholds` |
| Theorem A (connectedness) | `theorem_A` |
| Corollary 1.1 (dichotomy) | `corollary_1_1` |
| Theorem B (infinitely many components) | `theorem_B` |
| Theorem C (square-adjacent heights) | `theorem_C` |
| Theorem D for `h ≥ 5`, nonpronic heights: `𝒟_h`, `𝒜_h`, their complements, `Δ_h` | `theorem_D_i`, `theorem_D_i_active` |
| Theorem D for `h ≥ 5`: `𝒟_h` and `𝒜_h` are an interval or have infinitely many components | `realPoints` |
| Theorem E (the heights `1`, `3`, `4` and `7`) | `theorem_E` |
| Theorems D and E: `𝒟_h`, its complement and `Δ_h` at every nonpronic height `h ≥ 1` | `theorem_D_all` |
| Corollary 1.2 (`𝒟_h` has finitely many components if and only if `h` is pronic) | `corollary_1_2` |
| Corollary 1.3 (Solomyak's diagonal trace) | `corollary_1_3` |
-/

namespace PronicHeights

open Pronic Set

/-! ## The two halves use the same sets -/

theorem R_eq (h : ℕ) : Spec.R h = ShortVersion.R h := rfl

theorem Z_eq (h : ℕ) : Spec.Z h = ShortVersion.Z h := rfl

theorem C_eq (h : ℕ) : Spec.C h = ShortVersion.C h := rfl

theorem D_eq (h : ℕ) : Spec.D h = ShortVersion.D h := rfl

theorem A_eq (h : ℕ) : Spec.A h = ShortVersion.A h := rfl

/-! ## The theorems -/

/-- **Proposition 2.4.** The core is the closure of the interior of the root closure, and of its own
interior. -/
theorem proposition_2_4 {h : ℕ} (hh : 1 ≤ h) :
    Spec.C h = closure (interior (Spec.Z h)) ∧ Spec.C h = closure (interior (Spec.C h)) :=
  Pronic.proposition_2_4 hh

/-- **Proposition 3.2** for `q ≥ 3` (pronic continuation): at height `q(q-1)` every point of `(1/q, 1)` is
a double zero of an admissible series. -/
theorem pronicContinuation : PronicContinuation := fun q hq t ht => by
  obtain ⟨ρ, hρ⟩ := ShortVersion.exists_tribonacci
  have h1 : Spec.D (q * (q - 1)) = Ico (q : ℝ)⁻¹ 1 :=
    ((ShortVersion.connected_heights_double_zeros ρ hρ q _ (by omega) rfl).1 hq).1
  rw [h1]
  exact ⟨ht.1.le, ht.2⟩

/-- **Proposition 3.2** at height two: with the tribonacci constant `ρ`, the real root of `ρ³ = ρ² + ρ + 1`,
the real double zeros are `1/2` and the points of `[1/ρ, 1)`; the active ones are those of the interval. -/
theorem height_two : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + ρ + 1 ∧ Spec.D 2 = {1 / 2} ∪ Ico ρ⁻¹ 1 ∧
    Spec.A 2 = Ico ρ⁻¹ 1 := by
  obtain ⟨ρ, hρ⟩ := ShortVersion.exists_tribonacci
  exact ⟨ρ, hρ.1, hρ.2, ShortVersion.height_two ρ hρ⟩

/-- **Theorem A** (connectedness): `𝒞_h` is connected if and only if `h = q(q-1)`; it is then locally
connected, and at every other height it has at least five components. The full closure without the
origin is connected and locally connected at every height. -/
theorem theorem_A : Spec.TheoremA := fun h hh => by
  obtain ⟨h1, h2, h3, h4⟩ := ShortVersion.main_theorem h hh
  exact ⟨h1, fun ⟨q, hq, e⟩ => (ShortVersion.connected_heights_retract q h hq e).1, h2, h3, h4⟩

/-- **Corollary 1.1** (dichotomy): for `h ≥ 5` the core is connected if `h` is pronic, and otherwise
it has infinitely many components with nonempty planar interior. -/
theorem corollary_1_1 : Spec.CorollaryDichotomy := corollary_1_1_of pronicContinuation

/-- **Theorem B** (infinitely many components). -/
theorem theorem_B : Spec.TheoremB := theorem_B_of pronicContinuation

/-- **Theorem C** (square-adjacent heights). -/
theorem theorem_C : Spec.TheoremC := Pronic.theorem_C

/-- **Theorem D(i)** for `h ≥ 5`: at every nonpronic height, the set `𝒟_h` of real double zeros, its
complement in `(0,1)` and the diagonal set `Δ_h` have infinitely many components. -/
theorem theorem_D_i {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.RealTracesSplit h :=
  Pronic.theorem_D_i h5 hp

/-- **Theorem D(i)** for `h ≥ 5`, the active set: at every nonpronic height, the set `𝒜_h` of real points
of the core in `(0,1)` and its complement in `(0,1)` have infinitely many components. -/
theorem theorem_D_i_active {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.ActiveTracesSplit h :=
  Pronic.theorem_D_i_active h5 hp

/-- **Theorem D**, the dichotomy on the real line. Let `h ≥ 5`. If `h = q(q-1)`, then the set `𝒟_h` of
real double zeros and the set `𝒜_h` of real points of the core in `(0,1)` are both the interval
`[1/q, 1)`. Otherwise both have infinitely many components. -/
theorem realPoints {h : ℕ} (h5 : 5 ≤ h) :
    (∀ q : ℕ, 2 ≤ q → h = q * (q - 1) → Spec.D h = Ico (q : ℝ)⁻¹ 1 ∧ Spec.A h = Ico (q : ℝ)⁻¹ 1) ∧
      (¬ Spec.IsPronic h → Spec.InfinitelyManyComponentsR (Spec.D h) ∧
        Spec.InfinitelyManyComponentsR (Spec.A h)) :=
  realPoints_of pronicContinuation h5

/-- **Theorem E** (the heights `1`, `3`, `4` and `7`): the sets `𝒟_h`, `(0,1) ∖ 𝒟_h` and `Δ_h` have infinitely
many components, and infinitely many gaps of `𝒟_h`, separated by points of `𝒟_h ∩ Δ_h`, accumulate at a point
of `𝒜_h` within `10⁻⁸⁷` of the least double zero. -/
theorem theorem_E : Spec.TheoremE := Gaps.theorem_E

/-- **Theorems D and E**: at every nonpronic height `h ≥ 1` the sets `𝒟_h`, `(0,1) ∖ 𝒟_h` and `Δ_h` have
infinitely many components. -/
theorem theorem_D_all : Spec.TheoremD := Gaps.theorem_D_all

/-- **Corollary 1.2**: for `h ≥ 1`, the set `𝒟_h` has finitely many components if and only if `h` is
pronic. -/
theorem corollary_1_2 : Spec.CorollaryRealDichotomy := by
  obtain ⟨ρ, -, -, h2, -⟩ := height_two
  exact Gaps.corollary_1_2_of pronicContinuation h2

/-- **Corollary 1.3** (Solomyak's diagonal trace). -/
theorem corollary_1_3 : Spec.CorollarySolomyak := Gaps.corollary_1_3

end PronicHeights

#print axioms PronicHeights.proposition_2_4
#print axioms PronicHeights.pronicContinuation
#print axioms PronicHeights.height_two
#print axioms PronicHeights.theorem_A
#print axioms PronicHeights.corollary_1_1
#print axioms PronicHeights.theorem_B
#print axioms PronicHeights.theorem_C
#print axioms PronicHeights.theorem_D_i
#print axioms PronicHeights.theorem_D_i_active
#print axioms PronicHeights.realPoints
#print axioms PronicHeights.theorem_E
#print axioms PronicHeights.theorem_D_all
#print axioms PronicHeights.corollary_1_2
#print axioms PronicHeights.corollary_1_3
