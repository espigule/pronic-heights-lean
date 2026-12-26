import Review.ShortVersion
import ArithmeticTopology.FrameworkExteriorLiteral
import ArithmeticTopology.ThreeExteriorPieces
import ArithmeticTopology.ReciprocalGluingTheorem
import Pronic
import Gaps.Results

/-!
# The theorems of the paper, proved without hypotheses

*The closure of the nonreal roots of bounded-height polynomials is connected exactly at pronic
heights*. The statements are those of `Pronic/Statements.lean`, which uses Mathlib only. This file
joins the parts of the formalization:

* `ArithmeticTopology` (1,191 modules), summarized in `Review/ShortVersion.lean`, proves Theorem A. It
  contains the certificates for the pronic heights, that is, Proposition 3.2 of the paper;
* `Pronic` (24 modules) proves that at every nonpronic height `h ≥ 5` the sets `𝒞_h`, `𝒟_h`, `𝒜_h` and
  `Δ_h` have infinitely many components, and derives Theorem B and Corollary 1.1 from Proposition 3.2. It also
  states the results of Sections 2, 4 and 7 in the form of the paper;
* `Gaps` (33 modules) proves Theorem E, on the real double zeros at the heights `1`, `3`, `4` and `7`.

The theorems and corollaries of the introduction:

| paper | here |
|---|---|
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

The propositions, corollaries and theorems of Sections 2 to 5 follow at the end of the file. The table of all numbered
statements of the paper, with those that are proved in `Pronic/*.lean` alone, is in `../STATEMENTS.md`.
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

/-! ## Results of Sections 2 to 5 -/

/-- **The two known properties (2.1)** of the set `Σ_h` of the points `c`, `|c| > 1`, such that `1/c` is a zero of an
admissible series: it contains the annulus `1 < |c| < √(h+1)` in its interior, and it is connected and locally
connected. The paper quotes them from the literature. -/
theorem known_properties {h : ℕ} (hh : 1 ≤ h) :
    {c : ℂ | 1 < ‖c‖ ∧ ‖c‖ < Real.sqrt ((h : ℝ) + 1)} ⊆ interior (SigmaSet h) ∧
      IsConnected (SigmaSet h) ∧ LocallyConnectedSpace (SigmaSet h) := by
  have e : SigmaSet h = Spec.Z h ∩ {z | 1 < ‖z‖} := by
    rw [(proposition_2_1 hh).1, (proposition_2_3 hh).1.1]; rfl
  refine ⟨interior_maximal ?_ ?_, ?_, ?_⟩
  · rintro c ⟨h1, h2⟩
    have h3 : ‖c‖ ^ 2 < (h : ℝ) + 1 := (Real.lt_sqrt (norm_nonneg c)).1 h2
    have h4 : ((h : ℝ) + 1)⁻¹ < ‖c‖ ^ 2 := by
      have h5 : (1 : ℝ) ≤ (h : ℝ) + 1 := by linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
      have h6 : ((h : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h5
      nlinarith
    rw [e]
    exact ⟨C_subset_Z (interior_subset (core_annulus hh h4 h3)), h1⟩
  · exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  · rw [e]; exact ArithmeticTopology.FrameworkExteriorLiteral.root_open_exterior_connected hh
  · rw [e]; exact ArithmeticTopology.FrameworkExteriorLiteral.root_open_exterior_locallyConnected hh

/-- **Proposition 2.4.** The core is the closure of the interior of the root closure, and of its own
interior. -/
theorem proposition_2_4 {h : ℕ} (hh : 1 ≤ h) :
    Spec.C h = closure (interior (Spec.Z h)) ∧ Spec.C h = closure (interior (Spec.C h)) :=
  Pronic.proposition_2_4 hh

/-- **Proposition 2.5** (Peano structure of the core). -/
theorem proposition_2_5 : Spec.PeanoStructure := Pronic.proposition_2_5

/-- **Proposition 3.3** (connected pronic cores). Let `h = q(q-1)` with `q ≥ 2`, and let `a` be `q` if `q ≥ 3` and the
tribonacci constant if `q = 2`. The real points of the core are `[-a, -1/a] ∪ [1/a, a]`. The core is connected and
locally connected, it is a strong deformation retract of `𝒵_h ∖ {0}`, and its complement in that set consists of the
four real intervals `[-h-1, -a)`, `(-1/a, -1/(h+1)]`, `[1/(h+1), 1/a)` and `(a, h+1]`. -/
theorem proposition_3_3 {q h : ℕ} (hq : 2 ≤ q) (hh : h = q * (q - 1)) :
    ∃ a : ℝ, (3 ≤ q → a = q) ∧ (q = 2 → 1 < a ∧ a ^ 3 = a ^ 2 + a + 1) ∧
      {x : ℝ | (x : ℂ) ∈ Spec.C h} = Icc (-a) (-a⁻¹) ∪ Icc a⁻¹ a ∧
      IsConnected (Spec.C h) ∧ LocallyConnectedSpace (Spec.C h) ∧
      ShortVersion.IsStrongDeformationRetract (Spec.C h) (Spec.Z h \ {0}) ∧
      Spec.Z h \ (Spec.C h ∪ {0}) = Complex.ofReal '' (Ico (-(h : ℝ) - 1) (-a) ∪
        Ioc (-a⁻¹) (-((h : ℝ) + 1)⁻¹) ∪ Ico ((h : ℝ) + 1)⁻¹ a⁻¹ ∪ Ioc a ((h : ℝ) + 1)) := by
  obtain ⟨ρ, hρ⟩ := ShortVersion.exists_tribonacci
  have h1 : 1 ≤ h := by rw [hh]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨t1, t2, -, -⟩ := ShortVersion.connected_heights_real_trace ρ hρ q h hq hh _ rfl
  obtain ⟨r1, r2⟩ := ShortVersion.connected_heights_retract q h hq hh
  refine ⟨if q = 2 then ρ else (q : ℝ), fun h3 => if_neg (by omega), fun h2 => ?_, t1,
    (theorem_A h h1).1.2 ⟨q, hq, hh⟩, r1, r2, t2⟩
  rw [if_pos h2]
  exact hρ

/-- **Proposition 3.4** (endpoint activation). Let `q ≥ 3`. At the height `q²` the double zero `1/(q+1)` is isolated in
`𝒟_h` and is not active. For `q² + 1 ≤ h ≤ q(q+1)` the greatest real point of the core is `q + 1`. -/
theorem proposition_3_4 {q : ℕ} (hq : 3 ≤ q) :
    (((q : ℝ) + 1)⁻¹ ∈ Spec.D (q ^ 2) ∧
      (∃ ε > 0, ∀ r ∈ Spec.D (q ^ 2), |r - ((q : ℝ) + 1)⁻¹| < ε → r = ((q : ℝ) + 1)⁻¹) ∧
      ((q : ℝ) + 1)⁻¹ ∉ Spec.A (q ^ 2)) ∧
    ∀ h : ℕ, q ^ 2 + 1 ≤ h → h ≤ q * (q + 1) → IsGreatest {x : ℝ | (x : ℂ) ∈ Spec.C h} ((q : ℝ) + 1) := by
  obtain ⟨-, ⟨h1, h2, h3, -, -⟩, h4, -, -⟩ := ShortVersion.thresholds q hq
  exact ⟨⟨h1, h2, h3⟩, fun h hl hu => (h4 h hl hu).1⟩

/-- **Proposition 4.4** (separation criterion). -/
theorem proposition_4_4 : Spec.SeparationCriterion := Pronic.proposition_4_4

/-- **Corollary 4.5** (above a pronic height). For `p ≥ 4` the series `f_p = (1 - pz)²/(1 - z)` is live at `1/p` for the
heights `p(p-1) + 1, …, p² - 3`, by condition (a). At each of these heights the four points `±p, ±1/p` belong to the
component of the core that contains the unit circle. -/
theorem corollary_4_5 {p h₀ H : ℕ} (hp : 4 ≤ p) (h1 : h₀ = p * (p - 1) + 1) (h2 : H = p ^ 2 - 3) :
    (Spec.Live (fCoeff p) (1 / (p : ℝ)) (((p : ℤ) - 1) ^ 2 - 1) h₀ H ∧
      Spec.CondA (fCoeff p) (1 / (p : ℝ)) (((p : ℤ) - 1) ^ 2 - 1) h₀) ∧
    ∀ h, h₀ ≤ h → h ≤ H → ∀ w ∈ Spec.fourPoints (p : ℂ), w ∈ connectedComponentIn (Spec.C h) 1 := by
  have hp16 : 16 ≤ p ^ 2 := by nlinarith
  constructor
  · have e1 : (h₀ : ℤ) = (p : ℤ) * (p - 1) + 1 := by
      rw [h1]; push_cast [Nat.cast_sub (by omega : 1 ≤ p)]; ring
    have e2 : (H : ℤ) = (p : ℤ) ^ 2 - 3 := by
      rw [h2]; push_cast [Nat.cast_sub (by omega : 3 ≤ p ^ 2)]; ring
    have h3 := corollary_4_5_live (p := (p : ℤ)) (by exact_mod_cast hp) e1 e2
    rwa [Int.cast_natCast] at h3
  · intro h h3 h4 w hw
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    refine (theorem_B (r + 1) h (by omega) ?_ (by omega) ?_).2.2.2 ?_ w hw
    · rw [Nat.add_sub_cancel]; nlinarith
    · rw [Nat.add_sub_cancel]; omega
    · rw [Nat.add_sub_cancel]; omega

/-- **Corollary 4.7** (persistence under changes of alphabet). -/
theorem corollary_4_7 : Spec.SparseAlphabets := Pronic.corollary_4_7

/-- **Proposition 5.1** (residual planar separation). At the heights `1`, `3` and `4` the exterior core
`𝒞_h ∩ {|z| > 1}` has at least three components. -/
theorem proposition_5_1 {h : ℕ} (hh : h = 1 ∨ h = 3 ∨ h = 4) :
    ∃ p : Fin 3 → ℂ, (∀ i, p i ∈ Spec.C h ∩ {z | 1 < ‖z‖}) ∧
      Function.Injective fun i => connectedComponentIn (Spec.C h ∩ {z | 1 < ‖z‖}) (p i) := by
  refine ArithmeticTopology.ThreeExteriorPieces.nonpronic_three_exterior_components (by omega) ?_
  rintro ⟨q, hq, e⟩
  rcases Nat.lt_or_ge q 3 with h3 | h3
  · obtain rfl : q = 2 := by omega
    omega
  · have : 3 * 2 ≤ q * (q - 1) := Nat.mul_le_mul h3 (by omega)
    omega

/-- **Lemma 5.2** (reciprocal gluing). Let `K` be a subset of `{|z| > 1}` that is invariant under conjugation and
contains `{1 < |z| < b}` for some `b > 1`, and let `K₀` be its component that contains this annulus. The components of
`K ∪ 𝕋 ∪ ι(K)` are `K₀ ∪ 𝕋 ∪ ι(K₀)` and the sets `B` and `ι(B)`, where `B` is any other component of `K`.
Connectedness is preserved, and `m` components give `2m - 1`. -/
theorem lemma_5_2 (K : Set ℂ) (b : ℝ) (hout : ∀ z ∈ K, 1 < ‖z‖) (hconj : ∀ z ∈ K, (starRingEnd ℂ) z ∈ K)
    (hb : 1 < b) (hann : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < b → z ∈ K) :
    let comps : Set ℂ → Set (Set ℂ) := fun S => {B | ∃ z ∈ S, connectedComponentIn S z = B}
    let glued : Set ℂ → Set ℂ := fun S => S ∪ {z | ‖z‖ = 1} ∪ (fun z => z⁻¹) '' S
    ∃ K₀ ∈ comps K, {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < b} ⊆ K₀ ∧
      comps (glued K) = insert (glued K₀)
        ((comps K \ {K₀}) ∪ (fun B => (fun z => z⁻¹) '' B) '' (comps K \ {K₀})) ∧
      (IsConnected (glued K) ↔ IsConnected K) ∧
      ((comps K).Finite → (comps (glued K)).Finite ∧ (comps (glued K)).ncard = 2 * (comps K).ncard - 1) := by
  obtain ⟨K₀, h1, h2, h3, h4, h5⟩ :=
    ArithmeticTopology.ReciprocalGluingTheorem.reciprocal_gluing K b hout hconj hb hann
  exact ⟨K₀, h1, h2, h3, h4, h5⟩

end PronicHeights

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
#print axioms PronicHeights.known_properties
#print axioms PronicHeights.proposition_2_4
#print axioms PronicHeights.proposition_2_5
#print axioms PronicHeights.proposition_3_3
#print axioms PronicHeights.proposition_3_4
#print axioms PronicHeights.proposition_4_4
#print axioms PronicHeights.corollary_4_5
#print axioms PronicHeights.corollary_4_7
#print axioms PronicHeights.proposition_5_1
#print axioms PronicHeights.lemma_5_2
