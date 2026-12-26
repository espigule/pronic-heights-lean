import Pronic.ActiveTraces
import Pronic.PronicBound
import ArithmeticTopology.ActualRegularity
import ArithmeticTopology.WholeRootConnectedness
import ArithmeticTopology.FullRootLocalConnectedness

/-!
# Main results

The definitions are those of `Pronic/Statements.lean`. The files `ArithmeticTopology/*` use the same sets
under other names; the equalities at the beginning of this file and of `Pronic/ActiveTraces.lean` say so.

**Proved without hypotheses.**

| paper | here |
|---|---|
| Proposition 2.3: the real points of `𝒵_h`; an annulus in the interior of `𝒞_h` | `real_slice`, `core_annulus` |
| Theorem A, last sentence: `𝒵_h ∖ {0}` is connected and locally connected | `nonzero_root_closure` |
| Proposition 2.4: `𝒞_h` is the closure of the interior of `𝒵_h` and of its own interior | `proposition_2_4` |
| Theorem A for `h ≥ 5`: if `𝒞_h` is connected, then `h` is pronic | `isPronic_of_isConnected` |
| Corollary 1.1, nonpronic heights: infinitely many components with planar interior | `nonpronic_components` |
| Theorem B without its last clause | `theorem_B_interior` |
| Theorem C | `theorem_C` |
| Theorem D(i) for `h ≥ 5`: `𝒟_h`, its complement, `Δ_h`; the active set `𝒜_h`, its complement | `theorem_D_i`, `theorem_D_i_active` |
| Lemma 2.6: `𝒜_h ⊆ 𝒟_h` | `A_subset_D` |
| Lemma 2.7, last sentence: intervals of double zeros are active | `interval_subset_A` |

The other numbered statements of Sections 2, 4 and 7 are in `Pronic/SectionTwo.lean` (2.1 to 2.3), `Pronic/Peano.lean`
(2.5), `Pronic/DoubleZeros.lean` (2.6 and 2.7), `Pronic/Criterion.lean` (4.4 to 4.6 and 7.2) and
`Pronic/Alphabets.lean` (4.7).

**The pronic heights `h ≥ 6`.** One statement remains: `PronicContinuation`, which is Proposition 3.2 of
the paper for `q ≥ 3`. It says that at height `q(q-1)` every point of `(1/q, 1)` is a double zero. From it
we derive

| paper | here |
|---|---|
| Proposition 3.3 for `q ≥ 3`: real trace, connectedness, local connectedness of the core | `pronic_core` |
| Theorem A for `h ≥ 5` | `theorem_A_large` |
| Corollary 1.1 | `corollary_1_1_of` |
| Theorem B | `theorem_B_of` |
| Theorem D for `h ≥ 5`: `𝒟_h` and `𝒜_h` are an interval if `h` is pronic, and otherwise have infinitely many components | `realPoints_of` |

The Lean 4.19 development of Theorem A proves `PronicContinuation`, by exact certificates in several
hundred files (`ArithmeticTopology.PronicDoubleZeroClassification.double_zero_set`). There, the file
`Review/PronicHeights.lean` removes the hypothesis.
-/

open Set Topology

namespace Pronic

/-! ### The two families of files use the same sets -/

theorem R_eq (h : ℕ) : Spec.R h = ArithmeticTopology.rootSet (h : ℤ) := rfl

theorem Z_eq (h : ℕ) : Spec.Z h = ArithmeticTopology.rootClosure (h : ℤ) := rfl

theorem C_eq (h : ℕ) : Spec.C h = ArithmeticTopology.coreClosure (h : ℤ) := rfl

/-! ### Results without hypotheses -/

/-- **Proposition 2.4.** The core is the closure of the interior of the root closure, and of its own
interior. -/
theorem proposition_2_4 {h : ℕ} (hh : 1 ≤ h) :
    Spec.C h = closure (interior (Spec.Z h)) ∧ Spec.C h = closure (interior (Spec.C h)) :=
  ⟨ArithmeticTopology.ActualRegularity.core_eq_closure_interior_rootClosure hh,
    ArithmeticTopology.ActualRegularity.core_eq_closure_interior_core hh⟩

theorem denseInterior : Cascade.DenseInterior := fun _ hh => (proposition_2_4 hh).2.le

/-- **Proposition 2.3**, the real slice: a real number `x ≠ 0` is a limit of roots if and only if
`1/(h+1) ≤ |x| ≤ h+1`. -/
theorem real_slice {h : ℕ} (hh : 1 ≤ h) (x : ℝ) :
    (x : ℂ) ∈ Spec.Z h ↔ x = 0 ∨ (((h : ℝ) + 1)⁻¹ ≤ |x| ∧ |x| ≤ (h : ℝ) + 1) :=
  ArithmeticTopology.RealSlice.real_rootClosure_iff hh x

/-- **Proposition 2.3**, the annulus: every `z` with `1/(h+1) < |z|² < h+1` is an interior point of the
core. -/
theorem core_annulus {h : ℕ} (hh : 1 ≤ h) {z : ℂ} (h1 : ((h : ℝ) + 1)⁻¹ < ‖z‖ ^ 2)
    (h2 : ‖z‖ ^ 2 < (h : ℝ) + 1) : z ∈ interior (Spec.C h) :=
  ArithmeticTopology.WholePlaneGeometry.annulus_mem_interior_core hh h1 h2

/-- **Theorem A**, last sentence: at every height the full root closure without the origin is connected and
locally connected. -/
theorem nonzero_root_closure {h : ℕ} (hh : 1 ≤ h) :
    IsConnected (Spec.Z h \ {0}) ∧ LocallyConnectedSpace (Spec.Z h \ {0} : Set ℂ) := by
  refine ⟨ArithmeticTopology.WholeRootConnectedness.nonzero_rootClosure_connected hh, ?_⟩
  have hD : LocallyConnectedSpace (Spec.Z h) :=
    ArithmeticTopology.FullRootLocalConnectedness.rootClosure_locallyConnected hh
  have hopen : IsOpen ((Subtype.val : Spec.Z h → ℂ) ⁻¹' (Spec.Z h \ {0})) := by
    have e : (Subtype.val : Spec.Z h → ℂ) ⁻¹' (Spec.Z h \ {0}) = Subtype.val ⁻¹' ({0} : Set ℂ)ᶜ := by
      ext z
      exact ⟨fun hz => hz.2, fun hz => ⟨z.2, hz⟩⟩
    rw [e]
    exact isClosed_singleton.isOpen_compl.preimage continuous_induced_dom
  have hsub : Spec.Z h \ {0} ⊆ Spec.Z h := fun _ hz => hz.1
  exact (Topology.IsOpenEmbedding.inclusion hsub hopen).locallyConnectedSpace

/-- **Theorem C** (square-adjacent heights). -/
theorem theorem_C : Spec.TheoremC := Cascade.theoremC_of denseInterior

/-- **Theorem B** without its last clause, which says that for `h > p(p-1)` the four points lie in the
component of the unit circle. -/
theorem theorem_B_interior {p h : ℕ} (hp : 3 ≤ p) (h1 : (p - 1) ^ 2 + 1 ≤ h) (h2 : h ≤ p ^ 2 - 3)
    (h3 : h ≠ p * (p - 1)) :
    Spec.InfinitelyManyComponents (Spec.C h) ∧
      (∀ w ∈ Spec.fourPoints (p : ℂ),
        Spec.InteriorComponentsAccumulate (Spec.C h) w ∧ ¬ Spec.LocallyConnectedAt (Spec.C h) w) ∧
      (h < p * (p - 1) → ∀ w ∈ Spec.fourPoints (p : ℂ), connectedComponentIn (Spec.C h) w = {w}) :=
  Cascade.theoremB_interior denseInterior hp h1 h2 h3

/-- **Corollary 1.1** at the nonpronic heights: for `h ≥ 5` not pronic, the core has infinitely many
connected components with nonempty planar interior. -/
theorem nonpronic_components {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) :
    {K | Spec.IsComponent (Spec.C h) K ∧ (interior K).Nonempty}.Infinite := by
  rcases Cascade.height_cases h h5 hp with ⟨p, h1, h2, h3, h4⟩ | ⟨q, k, h1, h2, rfl⟩
  · exact ((theorem_B_interior h1 h2 h3 h4).2.1 (p : ℂ) (by simp [Spec.fourPoints])).1.infinite
  · obtain ⟨t, -, -, ht⟩ := theorem_C q h1 k (by omega)
    exact (ht (t : ℂ) (by simp [Spec.fourPoints])).1.infinite

/-- **Theorem A** for `h ≥ 5`, one direction: a connected core has pronic height. -/
theorem isPronic_of_isConnected {h : ℕ} (h5 : 5 ≤ h) (hc : IsConnected (Spec.C h)) :
    Spec.IsPronic h := by
  by_contra hp
  refine (nonpronic_components h5 hp).mono (t := {Spec.C h}) ?_ (finite_singleton _)
  rintro K ⟨⟨z, hz, rfl⟩, -⟩
  exact hc.isPreconnected.connectedComponentIn hz

/-- **Theorem D(i)** for `h ≥ 5`: at every nonpronic height, the set `𝒟_h` of real double zeros, its
complement in `(0,1)` and the diagonal set `Δ_h` have infinitely many components. -/
theorem theorem_D_i {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.RealTracesSplit h :=
  Cascade.theoremD_large h5 hp

/-- **Theorem D(i)** for `h ≥ 5`, the active set: at every nonpronic height, the set `𝒜_h` of real points
of the core in `(0,1)` and its complement in `(0,1)` have infinitely many components. -/
theorem theorem_D_i_active {h : ℕ} (h5 : 5 ≤ h) (hp : ¬ Spec.IsPronic h) : Spec.ActiveTracesSplit h :=
  Cascade.theoremD_active h5 hp

/-- **Lemma 2.7**, last statement: an interval of double zeros consists of active points, and so do its
endpoints in `(0,1)`. -/
theorem interval_subset_A {h : ℕ} (hh : 1 ≤ h) {a b : ℝ} (hab : a < b) (hI : Ioo a b ⊆ Spec.D h) :
    Icc a b ∩ Ioo 0 1 ⊆ Spec.A h := by
  rw [D_eq] at hI
  exact ArithmeticTopology.DoubleZeroPersistence.double_zero_interval_subset_active hh hab hI

/-- **Lemma 3.1** for the set `𝒟_h`: at height `q(q-1)` every double zero is at least `1/q`. -/
theorem pronic_lower_bound {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : t ∈ Spec.D (q * (q - 1))) :
    (q : ℝ)⁻¹ ≤ t := by
  have hH : 1 ≤ q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨h0, h1, c, hc, hc0, hQ⟩ := (Cascade.mem_D_iff hH).1 ht
  obtain ⟨hv, hd⟩ := (Cascade.Q_ofReal h0.ne').1 hQ
  have hcast : ((q * (q - 1) : ℕ) : ℝ) = (q : ℝ) * (q - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hb : ∀ k, |((-c k : ℤ) : ℝ)| ≤ (q : ℝ) * (q - 1) := fun k => by
    rw [← hcast, Int.cast_neg, abs_neg]
    exact_mod_cast hc k
  have h2 : ∑' k : ℕ, ((-c (k + 1) : ℤ) : ℝ) * t ^ (k + 1) = 1 := by
    have h3 := (Cascade.summable_rval hc h0 h1).sum_add_tsum_nat_add 1
    have h4 : ∑' n, (c n : ℝ) * t ^ n = 0 := hv
    rw [h4, Finset.sum_range_one, hc0] at h3
    simp only [Int.cast_neg, neg_mul, tsum_neg]
    push_cast at h3
    linarith
  have h5 : ∑' k : ℕ, ((k : ℝ) + 1) * ((-c (k + 1) : ℤ) : ℝ) * t ^ k = 0 := by
    have hs : Summable fun n : ℕ => (n : ℝ) * (c n : ℝ) * t ^ n := Cascade.summable_rder hc h0 h1
    have h6 := hs.sum_add_tsum_nat_add 1
    have h7 : ∑' n : ℕ, (n : ℝ) * (c n : ℝ) * t ^ n = 0 := hd
    rw [h7, Finset.sum_range_one] at h6
    have h8 : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) * (c (k + 1) : ℝ) * t ^ (k + 1)) = 0 := by
      simpa using h6
    have h9 : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * (c (k + 1) : ℝ) * t ^ (k + 1)) =
        fun k : ℕ => (-t) * (((k : ℝ) + 1) * ((-c (k + 1) : ℤ) : ℝ) * t ^ k) := by
      funext k
      push_cast
      ring
    rw [h9, tsum_mul_left] at h8
    rcases mul_eq_zero.1 h8 with h | h
    · linarith
    · exact h
  have := pronic_double_zero_bound q hq (fun k => -c k) hb t (by rw [abs_of_pos h0]; exact h1) h2 h5
  rwa [abs_of_pos h0, one_div] at this

/-! ### The pronic heights -/

/-- **Proposition 3.2** for `q ≥ 3` (pronic continuation): at height `q(q-1)` every point of `(1/q, 1)` is
a double zero of an admissible series. It is a hypothesis in this file and a theorem of the Lean 4.19
development. -/
def PronicContinuation : Prop := ∀ q : ℕ, 3 ≤ q → Ioo (q : ℝ)⁻¹ 1 ⊆ Spec.D (q * (q - 1))

theorem D_pronic (hP : PronicContinuation) {q : ℕ} (hq : 3 ≤ q) :
    Spec.D (q * (q - 1)) = Ico (q : ℝ)⁻¹ 1 ∧ Spec.A (q * (q - 1)) = Ico (q : ℝ)⁻¹ 1 := by
  have hH : 1 ≤ q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have h0 : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have h1 : Ico (q : ℝ)⁻¹ 1 ⊆ Spec.A (q * (q - 1)) := fun t ht =>
    interval_subset_A hH (inv_lt_one_of_one_lt₀ hq1) (hP q hq) ⟨⟨ht.1, ht.2.le⟩, h0.trans_le ht.1, ht.2⟩
  have h2 : Spec.D (q * (q - 1)) ⊆ Ico (q : ℝ)⁻¹ 1 := fun t ht =>
    ⟨pronic_lower_bound (by omega) ht, ht.2.1⟩
  exact ⟨h2.antisymm (h1.trans (A_subset_D hH)), ((A_subset_D hH).trans h2).antisymm h1⟩

/-- **Proposition 3.3** for `q ≥ 3`: the real trace of the core at height `q(q-1)` is
`[-q, -1/q] ∪ [1/q, q]`, and the core is connected and locally connected. -/
theorem pronic_core (hP : PronicContinuation) {q : ℕ} (hq : 3 ≤ q) :
    (∀ x : ℝ, (x : ℂ) ∈ Spec.C (q * (q - 1)) ↔ (q : ℝ)⁻¹ ≤ |x| ∧ |x| ≤ q) ∧
      IsConnected (Spec.C (q * (q - 1))) ∧ LocallyConnectedSpace (Spec.C (q * (q - 1))) := by
  have hH : 1 ≤ q * (q - 1) := Nat.mul_pos (by omega) (by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hA := (D_pronic hP hq).2
  -- points with `|x| > 1`
  have key : ∀ x : ℝ, 1 < x → ((x : ℂ) ∈ Spec.C (q * (q - 1)) ↔ x ≤ q) := fun x hx => by
    have hx0 : 0 < x := by linarith
    have h1 : (x : ℂ) ∈ Spec.C (q * (q - 1)) ↔ x⁻¹ ∈ Spec.A (q * (q - 1)) := by
      constructor
      · intro h
        exact ⟨inv_pos.2 hx0, inv_lt_one_of_one_lt₀ hx, by rwa [Complex.ofReal_inv, inv_inv]⟩
      · rintro ⟨-, -, h⟩
        rwa [Complex.ofReal_inv, inv_inv] at h
    rw [h1, hA]
    constructor
    · rintro ⟨h2, -⟩
      exact (inv_le_inv₀ (by linarith) hx0).1 h2
    · intro h2
      exact ⟨(inv_le_inv₀ (by linarith) hx0).2 h2, inv_lt_one_of_one_lt₀ hx⟩
  have habs : ∀ x : ℝ, (x : ℂ) ∈ Spec.C (q * (q - 1)) ↔ ((|x| : ℝ) : ℂ) ∈ Spec.C (q * (q - 1)) := by
    intro x
    rcases abs_cases x with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
    · rw [h, Complex.ofReal_neg]
      exact ⟨Cascade.C_neg, fun h' => by simpa using Cascade.C_neg h'⟩
  have hone : ((1 : ℝ) : ℂ) ∈ Spec.C (q * (q - 1)) := by
    rw [Complex.ofReal_one]; exact Cascade.one_mem_C hH
  have trace : ∀ x : ℝ, 1 ≤ |x| → ((x : ℂ) ∈ Spec.C (q * (q - 1)) ↔ |x| ≤ q) := fun x hx => by
    rw [habs]
    rcases hx.eq_or_lt with h | h
    · rw [← h]; exact ⟨fun _ => hq1.le, fun _ => hone⟩
    · exact key _ h
  refine ⟨fun x => ?_,
    ArithmeticTopology.ParameterConnectedness.core_connected_of_real_trace hH hq1.le trace,
    ArithmeticTopology.WholePlaneLocalConnectedness.core_locallyConnected_of_real_trace hH hq1.le trace⟩
  rcases le_or_gt 1 |x| with hx | hx
  · rw [trace x hx]
    exact (and_iff_right ((inv_lt_one_of_one_lt₀ hq1).le.trans hx)).symm
  · rw [habs]
    have h1 : ∀ y : ℝ, 0 < y → y < 1 → ((y : ℂ) ∈ Spec.C (q * (q - 1)) ↔ (q : ℝ)⁻¹ ≤ y) := by
      intro y hy0 hy1
      have h2 : (y : ℂ) ∈ Spec.C (q * (q - 1)) ↔ y ∈ Spec.A (q * (q - 1)) :=
        ⟨fun h => ⟨hy0, hy1, Cascade.C_inv h (by exact_mod_cast hy0.ne')⟩, fun h => by
          have := Cascade.C_inv h.2.2 (inv_ne_zero (by exact_mod_cast hy0.ne'))
          rwa [inv_inv] at this⟩
      rw [h2, hA]
      exact ⟨fun h => h.1, fun h => ⟨h, hy1⟩⟩
    rcases (abs_nonneg x).eq_or_lt with h0 | h0
    · rw [← h0]
      refine iff_of_false (fun h => ?_) (fun h => absurd h.1 (not_le.2 (inv_pos.2 (by linarith))))
      rw [Complex.ofReal_zero] at h
      exact ArithmeticTopology.Classification.zero_not_mem_core (Int.natCast_nonneg _) h
    · rw [h1 _ h0 hx]
      exact (and_iff_left (hx.le.trans hq1.le)).symm

/-- **Theorem A** for `h ≥ 5`, from the pronic continuation. -/
theorem theorem_A_large (hP : PronicContinuation) {h : ℕ} (h5 : 5 ≤ h) :
    (IsConnected (Spec.C h) ↔ Spec.IsPronic h) ∧
      (Spec.IsPronic h → LocallyConnectedSpace (Spec.C h)) := by
  have key : Spec.IsPronic h → IsConnected (Spec.C h) ∧ LocallyConnectedSpace (Spec.C h) := by
    rintro ⟨q, hq, rfl⟩
    have hq3 : 3 ≤ q := by
      by_contra hcon
      have : q = 2 := by omega
      subst this
      omega
    exact (pronic_core hP hq3).2
  exact ⟨⟨isPronic_of_isConnected h5, fun h => (key h).1⟩, fun h => (key h).2⟩

/-- **Theorem B**, from the pronic continuation. -/
theorem theorem_B_of (hP : PronicContinuation) : Spec.TheoremB :=
  Cascade.theoremB_of_connected (fun _ hq => (pronic_core hP hq).2.1) denseInterior

/-- **Corollary 1.1** (dichotomy), from the pronic continuation. -/
theorem corollary_1_1_of (hP : PronicContinuation) : Spec.CorollaryDichotomy := fun _ h5 =>
  ⟨(theorem_A_large hP h5).1.2, nonpronic_components h5⟩

/-- **The dichotomy on the real line**, from the pronic continuation. Let `h ≥ 5`. If `h = q(q-1)`, then
the set `𝒟_h` of real double zeros and the set `𝒜_h` of real points of the core in `(0,1)` are both the
interval `[1/q, 1)`. Otherwise both have infinitely many components. -/
theorem realPoints_of (hP : PronicContinuation) {h : ℕ} (h5 : 5 ≤ h) :
    (∀ q : ℕ, 2 ≤ q → h = q * (q - 1) → Spec.D h = Ico (q : ℝ)⁻¹ 1 ∧ Spec.A h = Ico (q : ℝ)⁻¹ 1) ∧
      (¬ Spec.IsPronic h → Spec.InfinitelyManyComponentsR (Spec.D h) ∧
        Spec.InfinitelyManyComponentsR (Spec.A h)) := by
  refine ⟨?_, fun hp => ⟨(theorem_D_i h5 hp).1, (theorem_D_i_active h5 hp).1⟩⟩
  rintro q hq rfl
  have hq3 : 3 ≤ q := by
    by_contra hcon
    have : q = 2 := by omega
    subst this
    omega
  exact D_pronic hP hq3

end Pronic
