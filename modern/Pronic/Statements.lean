import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Formal statements of the main results

Definitions use Mathlib only. The sets are `ℛ_h` (`R h`), `𝒵_h` (`Z h`), `𝒞_h` (`C h`), and on the real
line `𝒟_h` (`D h`), `𝒜_h` (`A h`) and `Δ_h` (`Delta h`). `R h`, `Z h`, `C h` are verbatim the definitions
of `Review/ShortVersion.lean` in the Lean 4.19 development of Theorem A.

The statements are `TheoremA`, `TheoremB`, `TheoremC`, `CorollaryDichotomy` (Corollary 1.1), for Theorem D at
the nonpronic heights `RealTracesSplit` and `ActiveTracesSplit`, `TheoremE`, `CorollaryRealDichotomy`
(Corollary 1.2) and `CorollarySolomyak` (Corollary 1.3). Where they are proved:

* `Pronic/MainResults.lean` proves `TheoremC`, `RealTracesSplit` and `ActiveTracesSplit` for `h ≥ 5`, and
  what the other statements say about the nonpronic heights `h ≥ 5`. It derives `TheoremB`,
  `CorollaryDichotomy`, `TheoremA` for `h ≥ 5` and the pronic heights of Theorem D from Proposition 3.2
  of the paper (`PronicContinuation`);
* `Gaps/Results.lean` proves `TheoremE`, `CorollarySolomyak` and `TheoremD`, that is, `RealTracesSplit` at all
  nonpronic heights `h ≥ 1`, and derives `CorollaryRealDichotomy` from Proposition 3.2;
* the Lean 4.19 development proves `TheoremA` and Proposition 3.2. There, `Review/PronicHeights.lean`
  proves all these theorems without hypotheses.

The last part has the statements of Proposition 2.5 (`PeanoStructure`), Proposition 4.4 (`SeparationCriterion`) and
Corollary 4.7 (`SparseAlphabets`), which are proved in `Pronic/Peano.lean`, `Pronic/Criterion.lean` and
`Pronic/Alphabets.lean`.
-/

open Polynomial Set Topology

namespace Pronic.Spec

noncomputable section

def HeightAtMost (h : ℕ) (p : ℤ[X]) : Prop := ∀ k : ℕ, |p.coeff k| ≤ (h : ℤ)

/-- `ℛ_h`: complex roots of nonzero integer polynomials of height at most `h`. -/
def R (h : ℕ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p ≠ 0 ∧ HeightAtMost h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

/-- `𝒵_h`, the root closure. -/
def Z (h : ℕ) : Set ℂ := closure (R h)

/-- `𝒞_h`, the planar core: the closure of the nonreal roots. -/
def C (h : ℕ) : Set ℂ := closure {z | z ∈ R h ∧ z.im ≠ 0}

/-- `h` is pronic: `h = q(q-1)` with `q ≥ 2`. -/
def IsPronic (h : ℕ) : Prop := ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)

/-- `K` is a connected component of `S`. -/
def IsComponent (S K : Set ℂ) : Prop := ∃ z ∈ S, K = connectedComponentIn S z

def InfinitelyManyComponents (S : Set ℂ) : Prop := {K | IsComponent S K}.Infinite

/-- `S` is locally connected at `w` in the weak sense: `w` has arbitrarily small connected
neighbourhoods in `S`, not necessarily open. Its negation implies that `S` is not locally
connected at `w` in the usual sense. -/
def LocallyConnectedAt (S : Set ℂ) (w : ℂ) : Prop :=
  ∀ U ∈ 𝓝 w, ∃ V : Set ℂ, V ⊆ U ∩ S ∧ IsConnected V ∧ V ∈ 𝓝[S] w

/-- Every neighbourhood of `w` contains infinitely many components of `S` with nonempty
planar interior. -/
def InteriorComponentsAccumulate (S : Set ℂ) (w : ℂ) : Prop :=
  ∀ ε > 0, {K | IsComponent S K ∧ (interior K).Nonempty ∧ K ⊆ Metric.ball w ε}.Infinite

/-- The four points `±w, ±1/w`. -/
def fourPoints (w : ℂ) : Set ℂ := {w, -w, w⁻¹, -w⁻¹}

/-- **Theorem A** (proved in the Lean 4.19 formalization). -/
def TheoremA : Prop := ∀ h : ℕ, 1 ≤ h →
  (IsConnected (C h) ↔ IsPronic h) ∧
  (IsPronic h → LocallyConnectedSpace (C h)) ∧
  (¬ IsPronic h → ∃ p : Fin 5 → ℂ, (∀ i, p i ∈ C h) ∧
      Function.Injective fun i => connectedComponentIn (C h) (p i)) ∧
  IsConnected (Z h \ {0}) ∧ LocallyConnectedSpace (Z h \ {0} : Set ℂ)

/-- **Theorem B**; see `Pronic.theorem_B_interior` and `Pronic.theorem_B_of`. -/
def TheoremB : Prop := ∀ p h : ℕ, 3 ≤ p → (p - 1) ^ 2 + 1 ≤ h → h ≤ p ^ 2 - 3 → h ≠ p * (p - 1) →
  InfinitelyManyComponents (C h) ∧
  (∀ w ∈ fourPoints (p : ℂ), InteriorComponentsAccumulate (C h) w ∧ ¬ LocallyConnectedAt (C h) w) ∧
  (h < p * (p - 1) → ∀ w ∈ fourPoints (p : ℂ), connectedComponentIn (C h) w = {w}) ∧
  (p * (p - 1) < h → ∀ w ∈ fourPoints (p : ℂ), w ∈ connectedComponentIn (C h) 1)

/-- The conclusion of Theorem C at one height with accumulation point `t`. -/
def SquareAdjacentAt (h : ℕ) (t : ℝ) : Prop :=
  ∀ w ∈ fourPoints (t : ℂ), InteriorComponentsAccumulate (C h) w ∧ ¬ LocallyConnectedAt (C h) w

/-- **Theorem C**: all three heights next to every square `q²`, `q ≥ 3`; see `Pronic.theorem_C`. -/
def TheoremC : Prop := ∀ q : ℕ, 3 ≤ q → ∀ k < 3,
  ∃ t : ℝ, 1 / ((q : ℝ) + 1) < t ∧ t < 1 / (q : ℝ) ∧ SquareAdjacentAt (q ^ 2 - 2 + k) t

/-- **Corollary 1.1** (dichotomy): from height `5` on, the core is connected at the pronic heights
and has infinitely many components with nonempty planar interior at all other heights. -/
def CorollaryDichotomy : Prop := ∀ h : ℕ, 5 ≤ h →
  (IsPronic h → IsConnected (C h)) ∧
  (¬ IsPronic h → {K | IsComponent (C h) K ∧ (interior K).Nonempty}.Infinite)

theorem InteriorComponentsAccumulate.infinite {S : Set ℂ} {w : ℂ}
    (hw : InteriorComponentsAccumulate S w) : {K | IsComponent S K ∧ (interior K).Nonempty}.Infinite := by
  refine Set.Infinite.mono ?_ (hw 1 one_pos)
  rintro K ⟨h1, h2, -⟩
  exact ⟨h1, h2⟩

/-- Corollary 1.1 follows from Theorems A, B and C; this is the printed proof. -/
theorem corollaryDichotomy_of_theorems (hA : TheoremA) (hB : TheoremB) (hC : TheoremC) :
    CorollaryDichotomy := by
  intro h h5
  refine ⟨fun hp => (hA h (by omega)).1.2 hp, fun hp => ?_⟩
  -- `p` is the least natural number with `h ≤ p²`
  obtain ⟨p, hp1, hp2⟩ : ∃ p : ℕ, h ≤ p ^ 2 ∧ (p - 1) ^ 2 < h := by
    classical
    have hex : ∃ p : ℕ, h ≤ p ^ 2 := ⟨h, by nlinarith⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hpos : 0 < Nat.find hex := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · have := Nat.find_spec hex
        rw [h0] at this
        omega
      · exact h0
    exact Nat.find_min hex (Nat.sub_lt hpos one_pos) hcon
  have hp3 : 3 ≤ p := by
    by_contra hlt
    have : p ≤ 2 := by omega
    have : p ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left this 2
    omega
  have hsq : 9 ≤ p ^ 2 := by nlinarith
  rcases le_or_gt h (p ^ 2 - 3) with hle | hgt
  · have hne : h ≠ p * (p - 1) := fun he => hp ⟨p, by omega, he⟩
    have := (hB p h hp3 (by omega) hle hne).2.1 (p : ℂ) (by simp [fourPoints])
    exact this.1.infinite
  · obtain ⟨t, -, -, ht⟩ := hC p hp3 (h - (p ^ 2 - 2)) (by omega)
    have hh : p ^ 2 - 2 + (h - (p ^ 2 - 2)) = h := by omega
    rw [hh] at ht
    exact (ht (t : ℂ) (by simp [fourPoints])).1.infinite

/-- The admissible series `1 + ∑_{k ≥ 1} aₖ wᵏ`; the coefficient of `w^(k+1)` is `a k`. -/
noncomputable def series (a : ℕ → ℤ) (w : ℂ) : ℂ := 1 + ∑' k : ℕ, (a k : ℂ) * w ^ (k + 1)

def Admissible (h : ℕ) (a : ℕ → ℤ) : Prop := ∀ k, |a k| ≤ (h : ℤ)

/-- `𝒟_h`, the real double zeros in `(0, 1)`. -/
def D (h : ℕ) : Set ℝ :=
  {t | 0 < t ∧ t < 1 ∧ ∃ a, Admissible h a ∧ series a t = 0 ∧ HasDerivAt (series a) 0 (t : ℂ)}

/-- `𝒜_h`, the active real trace: `t ∈ (0,1)` with `1/t ∈ 𝒞_h`. -/
def A (h : ℕ) : Set ℝ := {t | 0 < t ∧ t < 1 ∧ (t : ℂ)⁻¹ ∈ C h}

/-- `Δ_h`: the `λ ∈ (-1,1)` such that `(λ, λ)` is a limit of pairs `γ ≠ λ'` in `(-1,1)` of real
zeros of a common admissible series. -/
def Delta (h : ℕ) : Set ℝ :=
  {l | -1 < l ∧ l < 1 ∧ ((l, l) : ℝ × ℝ) ∈ closure {pr : ℝ × ℝ | pr.1 ≠ pr.2 ∧
    pr.1 ∈ Ioo (-1) 1 ∧ pr.2 ∈ Ioo (-1) 1 ∧
    ∃ a, Admissible h a ∧ series a (pr.1 : ℂ) = 0 ∧ series a (pr.2 : ℂ) = 0}}

def InfinitelyManyComponentsR (S : Set ℝ) : Prop :=
  {K | ∃ x ∈ S, K = connectedComponentIn S x}.Infinite

/-- Theorem D at a nonpronic height `h`, for the double zeros: `𝒟_h`, its complement in `(0,1)` and `Δ_h`
have infinitely many connected components. -/
def RealTracesSplit (h : ℕ) : Prop :=
  InfinitelyManyComponentsR (D h) ∧ InfinitelyManyComponentsR (Ioo 0 1 \ D h) ∧
    InfinitelyManyComponentsR (Delta h)

/-- Theorem D at a nonpronic height `h`, for the active set: `𝒜_h` and its complement in `(0,1)` have
infinitely many connected components. -/
def ActiveTracesSplit (h : ℕ) : Prop :=
  InfinitelyManyComponentsR (A h) ∧ InfinitelyManyComponentsR (Ioo 0 1 \ A h)

/-- `RealTracesSplit` at all nonpronic heights: Theorem D for `h ≥ 5` and Theorem E for `h = 1, 3, 4`. -/
def TheoremD : Prop := ∀ h : ℕ, 1 ≤ h → ¬ IsPronic h → RealTracesSplit h

/-- The gaps next to the least double zero. The set `𝒟_h` has a least element `v`, and infinitely many open
intervals without points of `𝒟_h`, separated from one another by points of `𝒟_h ∩ Δ_h`, accumulate at a point
`w ∈ 𝒜_h` with `|w - v| < ε`. The intervals are given by their right ends `x`: every neighbourhood of `w`
contains infinitely many `x ∈ 𝒟_h ∩ Δ_h` such that some interval `(y, x)` contains no point of `𝒟_h`. -/
def GapsNearMin (h : ℕ) (ε : ℝ) : Prop :=
  ∃ v w : ℝ, IsLeast (D h) v ∧ w ∈ A h ∧ |w - v| < ε ∧ ∀ δ > 0,
    {x | x ∈ D h ∧ x ∈ Delta h ∧ |x - w| < δ ∧ ∃ y, 0 < y ∧ y < x ∧ Disjoint (Ioo y x) (D h)}.Infinite

/-- Theorem E (the heights `1`, `3`, `4` and `7`). -/
def TheoremE : Prop := ∀ h : ℕ, h = 1 ∨ h = 3 ∨ h = 4 ∨ h = 7 →
  RealTracesSplit h ∧ GapsNearMin h (1 / 10 ^ 87)

/-- Corollary 1.2: the set `𝒟_h` has finitely many connected components exactly at the pronic heights. -/
def CorollaryRealDichotomy : Prop := ∀ h : ℕ, 1 ≤ h →
  (IsPronic h → {K | ∃ x ∈ D h, K = connectedComponentIn (D h) x}.Finite) ∧
  (¬ IsPronic h → InfinitelyManyComponentsR (D h))

/-- The pairs of real zeros in `(-1,1)` of a common admissible series. For `h = 1` this is the connectedness
locus `𝒩` of Solomyak for pairs of affine maps. -/
def PairLocus (h : ℕ) : Set (ℝ × ℝ) := {pr | pr.1 ∈ Ioo (-1) 1 ∧ pr.2 ∈ Ioo (-1) 1 ∧
  ∃ a, Admissible h a ∧ series a (pr.1 : ℂ) = 0 ∧ series a (pr.2 : ℂ) = 0}

/-- The diagonal trace: the points of the diagonal in the closure of the pairs of different zeros. -/
def DiagonalTrace (h : ℕ) : Set (ℝ × ℝ) :=
  closure (PairLocus h \ {pr | pr.1 = pr.2}) ∩ {pr | pr.1 = pr.2}

/-- Corollary 1.3, a conjecture of Solomyak: the diagonal trace at height one has infinitely many
connected components. -/
def CorollarySolomyak : Prop :=
  {K | ∃ x ∈ DiagonalTrace 1, K = connectedComponentIn (DiagonalTrace 1) x}.Infinite

/-! ### The separation criterion (Section 4.3)

The coefficient of `z^(k+1)` in the series is `a k`, so a degree `N ≥ 2` of the paper is an index `k = N - 1 ≥ 1`
here. -/

/-- Condition (a) of the paper: infinitely many coefficients larger than `m` can be lowered by one, and raising the
later coefficients to `h₀` regains the loss with a margin `η > 0`. -/
def CondA (a : ℕ → ℤ) (t : ℝ) (m : ℤ) (h₀ : ℕ) : Prop := ∃ η : ℝ, 0 < η ∧
  {k : ℕ | 1 ≤ k ∧ m < a k ∧ 1 + η ≤ ∑' j : ℕ, ((h₀ : ℝ) - a (k + 1 + j)) * t ^ (j + 1)}.Infinite

/-- Condition (b) of the paper: infinitely many coefficients less than `h₀` can be raised by one, and lowering the
later coefficients to `m` undoes the gain. -/
def CondB (a : ℕ → ℤ) (t : ℝ) (m : ℤ) (h₀ : ℕ) : Prop :=
  {k : ℕ | 1 ≤ k ∧ a k < h₀ ∧ 1 ≤ ∑' j : ℕ, ((a (k + 1 + j) : ℝ) - m) * t ^ (j + 1)}.Infinite

/-- The series with the coefficients `a` is *live* at `t = 1/β` for the heights `h₀, …, H`, with lowest digit `m`. It
is admissible at the height `h₀` and has a double zero at `t`; its coefficients of degree at least two are at least
`m`; the three inequalities (4.1) hold with `ℓ = H - m`; and condition (a) or (b) holds. (The paper also asks for
`t < (H² + 4)^(-1/4)`, which is not needed here.) -/
structure Live (a : ℕ → ℤ) (t : ℝ) (m : ℤ) (h₀ H : ℕ) : Prop where
  m_nonneg : 0 ≤ m
  m_lt : m < h₀
  le : h₀ ≤ H
  admissible : Admissible h₀ a
  low : ∀ k, 1 ≤ k → m ≤ a k
  pos : 0 < t
  lt_one : t < 1
  value : series a t = 0
  deriv : HasDerivAt (series a) 0 (t : ℂ)
  ineq₁ : ((H : ℝ) - m) / (t⁻¹ - 1) < 2
  ineq₂ : 0 < 1 - ((H : ℝ) - m) / (t⁻¹ - 1) ^ 2
  ineq₃ : 0 < 2 * t⁻¹ - ((H : ℝ) - m) - 2 * H / (t⁻¹ - 1) ^ 2
  cond : CondA a t m h₀ ∨ CondB a t m h₀

/-- Infinitely many components with nonempty planar interior accumulate at `w` in each of the cores
`𝒞_{h₀}, …, 𝒞_H`; they are nested as the height increases, and they shrink to `w` uniformly in the height. -/
def NestedComponents (h₀ H : ℕ) (w : ℂ) : Prop :=
  ∃ (K : ℕ → ℕ → Set ℂ) (ε : ℕ → ℝ), Filter.Tendsto ε Filter.atTop (𝓝 0) ∧
    (∀ n h, h₀ ≤ h → h ≤ H →
      IsComponent (C h) (K n h) ∧ (interior (K n h)).Nonempty ∧ K n h ⊆ Metric.ball w (ε n)) ∧
    (∀ h, h₀ ≤ h → h ≤ H → Function.Injective fun n => K n h) ∧
    ∀ n h h', h₀ ≤ h → h ≤ h' → h' ≤ H → K n h ⊆ K n h'

/-- **Proposition 4.4** (separation criterion); see `Pronic.proposition_4_4`. -/
def SeparationCriterion : Prop := ∀ (a : ℕ → ℤ) (t : ℝ) (m : ℤ) (h₀ H : ℕ), Live a t m h₀ H →
  t ∈ A h₀ ∧ (∀ w ∈ fourPoints (t : ℂ), NestedComponents h₀ H w) ∧
  (∀ h, h₀ ≤ h → h ≤ H → ∀ w ∈ fourPoints (t : ℂ), ¬ LocallyConnectedAt (C h) w) ∧
  (CondB a t m h₀ → ∀ h, h₀ ≤ h → h ≤ H → ∀ w ∈ fourPoints (t : ℂ), connectedComponentIn (C h) w = {w})

/-! ### Two other results of Sections 2 and 4 -/

/-- Components of `S` accumulate at `x`: every neighbourhood of `x` meets infinitely many components. -/
def ComponentsAccumulateAt (S : Set ℂ) (x : ℂ) : Prop :=
  ∀ U ∈ 𝓝 x, {K | IsComponent S K ∧ (K ∩ U).Nonempty}.Infinite

/-- A *Peano compactum*: a compact set with locally connected components, of which only finitely many have
diameter at least `ε`, for every `ε > 0`. -/
def PeanoCompactum (S : Set ℂ) : Prop :=
  IsCompact S ∧ (∀ K, IsComponent S K → LocallyConnectedSpace K) ∧
    ∀ ε > 0, {K | IsComponent S K ∧ ε ≤ Metric.diam K}.Finite

/-- **Proposition 2.5** (Peano structure of the core); see `Pronic.proposition_2_5`. -/
def PeanoStructure : Prop := ∀ h : ℕ, 1 ≤ h → PeanoCompactum (C h) ∧
  ∀ x ∈ C h, (¬ LocallyConnectedAt (C h) x ↔ ComponentsAccumulateAt (C h) x) ∧
    (¬ LocallyConnectedAt (C h) x → x.im = 0)

/-- The nonreal zeros of the polynomials `1 + a₁ z + ⋯ + a_d z^d` with `d ≥ 1`, `a_d ≠ 0` and all `a_j` in
the alphabet `S`. -/
def nonrealZeros (S : Set ℤ) : Set ℂ :=
  {z | z.im ≠ 0 ∧ ∃ (d : ℕ) (a : ℕ → ℤ), 1 ≤ d ∧ a d ≠ 0 ∧ (∀ j, 1 ≤ j → j ≤ d → a j ∈ S) ∧
    1 + ∑ j ∈ Finset.Icc 1 d, (a j : ℂ) * z ^ j = 0}

/-- `𝒞(S)`, the core of an alphabet `S`. -/
def CS (S : Set ℤ) : Set ℂ := closure (nonrealZeros S)

/-- What both parts of Corollary 4.7 say about the alphabets `S` with `S₀ ⊆ S ⊆ [-H, H]`. There are nonreal
points `z₀, z₁, …` and radii `εₙ → 0`, the same for all these alphabets, such that the components of `𝒞(S)` that
contain the points `zₙ` are different from one another, and the one of `zₙ` lies within `εₙ` of `t`. The set
`𝒞(S)` contains `t` and is not locally connected there. If `S ⊆ T`, then the component of `zₙ` in `𝒞(S)` lies in
the component of `zₙ` in `𝒞(T)`. -/
def PersistentComponents (S₀ : Set ℤ) (H : ℤ) (t : ℂ) : Prop :=
  ∃ (z : ℕ → ℂ) (ε : ℕ → ℝ), (∀ n, (z n).im ≠ 0) ∧ Filter.Tendsto ε Filter.atTop (𝓝 0) ∧
    (∀ S, S₀ ⊆ S → S ⊆ Icc (-H) H →
      (∀ n, z n ∈ CS S ∧ connectedComponentIn (CS S) (z n) ⊆ Metric.ball t (ε n)) ∧
      Function.Injective (fun n => connectedComponentIn (CS S) (z n)) ∧
      t ∈ CS S ∧ ¬ LocallyConnectedAt (CS S) t) ∧
    ∀ S T, S ⊆ T → ∀ n, connectedComponentIn (CS S) (z n) ⊆ connectedComponentIn (CS T) (z n)

/-- **Corollary 4.7** (persistence under changes of alphabet); see `Pronic.corollary_4_7`. -/
def SparseAlphabets : Prop := ∀ p : ℤ,
  (3 ≤ p → PersistentComponents {-(2 * p - 1), (p - 1) ^ 2, (p - 1) ^ 2 + 1} (p * (p - 1) - 1) (1 / p) ∧
    ∀ S : Set ℤ, {-(2 * p - 1), (p - 1) ^ 2, (p - 1) ^ 2 + 1} ⊆ S →
      S ⊆ Icc (-(p * (p - 1) - 1)) (p * (p - 1) - 1) →
      connectedComponentIn (CS S) (1 / p) = {(1 / p : ℂ)}) ∧
  (4 ≤ p → PersistentComponents {-(2 * p - 1), (p - 1) ^ 2 - 1, (p - 1) ^ 2, p * (p - 1) + 1} (p ^ 2 - 3)
    (1 / p))

end

end Pronic.Spec
