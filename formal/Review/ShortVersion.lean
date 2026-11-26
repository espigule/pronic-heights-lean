import ArithmeticTopology.ExactMainClassification
import ArithmeticTopology.MainComponentBound
import ArithmeticTopology.WholeRootConnectedness
import ArithmeticTopology.FrameworkExteriorLiteral
import ArithmeticTopology.ConnectedHeightCounting
import ArithmeticTopology.ConnectedHeightAttachments
import ArithmeticTopology.PronicDoubleZeroClassification
import ArithmeticTopology.DoubleZeroLiteralBounds
import ArithmeticTopology.HeightTwoActiveTrace
import ArithmeticTopology.IntegerActivationPlateau
import ArithmeticTopology.SquareEndpointDoubleZeros
import ArithmeticTopology.SquareEndpointInactive
import ArithmeticTopology.ThresholdConnectivity
import ArithmeticTopology.IntegerActivationThreshold
import ArithmeticTopology.RealSlice

/-!
# Headline results of the short version, restated with self-contained definitions

This file restates the headline statements of the short journal version of
*Arithmetic topology of roots of bounded-height integer polynomials* in that
version's notation: a single index, the coefficient height `h`. It is the
companion of `Review/MainTheorem.lean` (which restates the full version's main
theorem) and follows the same rules.

* Only Mathlib and the definitions below are needed to read the statements.
* Each `*_eq` lemma shows that a definition below is the one used by the
  development: by `rfl`, except `D_eq`, which negates the digit sequence (the
  development writes admissible series as `1 - ∑ dₖ wᵏ`, the paper as
  `1 + ∑ aₖ wᵏ`; the alphabet `[-h, h] ∩ ℤ` is symmetric).
* Each theorem is derived from theorems of the development; no new mathematics
  is proved here beyond bookkeeping (casts, inversion, the uniqueness of the
  Tribonacci constant and, in `integer_heights`, the elementary clause for `ℛ_h`).

Notation of the short version (Sections 1 and 2):

| paper | here |
|---|---|
| `ℛ_h`, `𝒵_h = cl ℛ_h`, `𝒞_h = cl (ℛ_h ∖ ℝ)` | `R h`, `Z h`, `C h` |
| `X = {z : |z| > 1}`, `𝒞_h^ext = 𝒞_h ∩ X` | `exterior`, `Cext h` |
| `ℱ_h`: series `1 + ∑_{k≥1} aₖ wᵏ`, `aₖ ∈ [-h, h] ∩ ℤ` | `series a`, with `|a k| ≤ h` |
| `𝒟_h = {t ∈ (0,1) : f(t) = f'(t) = 0 for some f ∈ ℱ_h}` | `D h` |
| `𝒜_h = {t ∈ (0,1) : 1/t ∈ 𝒞_h}` | `A h` |
| `ρ > 1`, `ρ³ = ρ² + ρ + 1` | any `ρ` with `IsTribonacci ρ` |

Statements, by their labels in the short version (numbers are not used here,
because they move while the paper is edited):

* `main_theorem`: Connectedness classification (`thm:main`, Section 1);
* `count`: Counting connected heights (`cor:count`, Section 1);
* `connected_heights_double_zeros`, `connected_heights_real_trace`,
  `connected_heights_retract`: Connected heights (`thm:connected-heights`,
  Section 1), clauses (i), (ii), (iii);
* `thresholds`: Three arithmetic thresholds (`root:thm:thresholds`, Section 1);
* `integer_heights`: Three heights of an integer (`cor:integer-heights`, Section 1);
* `complete_active_high`: Double zeros at heights `q(q-1)`
  (`thm:complete-active-high`, Section 5);
* `height_two`: Height two (`tri:thm:double-zeros`, Section 5).
-/

open Polynomial Set

namespace ShortVersion

/-! ## Definitions -/

/-- An integer polynomial has *height at most* `h` when all its coefficients
have absolute value at most `h`. -/
def HeightAtMost (h : ℕ) (p : ℤ[X]) : Prop := ∀ k : ℕ, |p.coeff k| ≤ (h : ℤ)

/-- `ℛ_h`: complex roots of nonzero integer polynomials of height at most `h`.
(A nonzero polynomial with a root has degree at least one, so this is the
paper's family `𝒫_h` of polynomials of degree `d ≥ 1`.) -/
def R (h : ℕ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p ≠ 0 ∧ HeightAtMost h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

/-- `𝒵_h`: the root closure. -/
def Z (h : ℕ) : Set ℂ := closure (R h)

/-- `𝒞_h`: the planar core, the closure of the non-real roots. -/
def C (h : ℕ) : Set ℂ := closure {z | z ∈ R h ∧ z.im ≠ 0}

/-- The paper's `X = {z : |z| > 1}`, the open exterior of the unit disk. -/
def exterior : Set ℂ := {z | 1 < ‖z‖}

/-- `𝒞_h^ext = 𝒞_h ∩ X`: the exterior core. -/
def Cext (h : ℕ) : Set ℂ := C h ∩ exterior

/-- The power series `f(w) = 1 + ∑_{k ≥ 1} aₖ wᵏ`; the coefficient of `w^(k+1)`
is `a k`. It belongs to `ℱ_h` when `|a k| ≤ h` for every `k`. -/
noncomputable def series (a : ℕ → ℤ) (w : ℂ) : ℂ := 1 + ∑' k : ℕ, (a k : ℂ) * w ^ (k + 1)

/-- `𝒟_h`: the points `t ∈ (0,1)` at which some admissible series has a double
zero, `f(t) = f'(t) = 0`. Here `f'` is the complex derivative of the series at
the real point `t` (inside the unit disk the series is analytic, and this is the
derivative of the power series). -/
def D (h : ℕ) : Set ℝ :=
  {t | 0 < t ∧ t < 1 ∧ ∃ a : ℕ → ℤ, (∀ k, |a k| ≤ (h : ℤ)) ∧
    series a t = 0 ∧ HasDerivAt (series a) 0 (t : ℂ)}

/-- `𝒜_h`: the active points, `t ∈ (0,1)` with `1/t ∈ 𝒞_h`. -/
def A (h : ℕ) : Set ℝ := {t | 0 < t ∧ t < 1 ∧ (t : ℂ)⁻¹ ∈ C h}

/-- `ρ` is the Tribonacci constant: `ρ > 1` and `ρ³ = ρ² + ρ + 1`
(`tribonacci_unique` shows there is exactly one such real number). -/
def IsTribonacci (ρ : ℝ) : Prop := 1 < ρ ∧ ρ ^ 3 = ρ ^ 2 + ρ + 1

/-- `T` is a strong deformation retract of `S`: a homotopy `H : [0,1] × S → S`,
continuous on `[0,1] × S`, from the identity to a map into `T`, fixing `T`
pointwise at all times. -/
def IsStrongDeformationRetract (T S : Set ℂ) : Prop :=
  T ⊆ S ∧ ∃ H : ℝ × ℂ → ℂ,
    ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ S) ∧
    (∀ z ∈ S, H (0, z) = z) ∧
    (∀ z ∈ S, H (1, z) ∈ T) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ S, H (t, z) ∈ S) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ T, H (t, z) = z)

/-- The connected heights `1 ≤ h ≤ H`. -/
noncomputable def connectedHeights (H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 H).filter (fun h => IsConnected (C h))

/-! ## The definitions are those of the development -/

theorem R_eq (h : ℕ) : R h = ArithmeticTopology.rootSet (h : ℤ) := rfl

theorem Z_eq (h : ℕ) : Z h = ArithmeticTopology.rootClosure (h : ℤ) := rfl

theorem C_eq (h : ℕ) : C h = ArithmeticTopology.coreClosure (h : ℤ) := rfl

theorem A_eq (h : ℕ) : A h = ArithmeticTopology.DoubleZeroPersistence.activeParameters h := rfl

theorem isStrongDeformationRetract_iff (T S : Set ℂ) :
    IsStrongDeformationRetract T S ↔
      ArithmeticTopology.ConnectedHeightAttachments.IsStrongDeformationRetract T S := Iff.rfl

theorem connectedHeights_eq (H : ℕ) :
    connectedHeights H = ArithmeticTopology.ConnectedHeightCounting.heights H := rfl

/-- The paper's series with digits `a` is the development's series with digits `-a`. -/
theorem series_eq (a : ℕ → ℤ) :
    series a = ArithmeticTopology.RootSeries.integerDigitFunction (fun k => -a k) := by
  funext w
  simp only [series, ArithmeticTopology.RootSeries.integerDigitFunction, Int.cast_neg, neg_mul,
    tsum_neg, sub_neg_eq_add]

theorem D_eq (h : ℕ) : D h = ArithmeticTopology.DoubleZeroPersistence.doubleZeroParameters h := by
  ext t
  constructor
  · rintro ⟨h0, h1, a, ha, hf, hd⟩
    refine ⟨h0, h1, fun k => -a k, fun k => by simpa [abs_neg] using ha k, ?_, ?_⟩
    · rw [← series_eq]; exact hf
    · rw [← series_eq]; exact hd
  · rintro ⟨h0, h1, d, hd, hf, hder⟩
    have hs : series (fun k => -d k) = ArithmeticTopology.RootSeries.integerDigitFunction d := by
      rw [series_eq]; simp only [neg_neg]
    refine ⟨h0, h1, fun k => -d k, fun k => by simpa [abs_neg] using hd k, ?_, ?_⟩
    · rw [hs]; exact hf
    · rw [hs]; exact hder

/-! ## The Tribonacci constant -/

theorem rho_isTribonacci : IsTribonacci ArithmeticTopology.TribonacciParameter.rho := by
  obtain ⟨_, _, hc⟩ := ArithmeticTopology.TribonacciParameter.rho_spec
  refine ⟨ArithmeticTopology.TribonacciParameter.rho_bounds.2.2.1, ?_⟩
  simp only [ArithmeticTopology.HeightTwoPhaseDynamics.cubic] at hc
  linarith

theorem tribonacci_unique {ρ σ : ℝ} (hρ : IsTribonacci ρ) (hσ : IsTribonacci σ) : ρ = σ := by
  obtain ⟨h1, h2⟩ := hρ
  obtain ⟨h3, h4⟩ := hσ
  have hfac : (ρ - σ) * (ρ ^ 2 + ρ * σ + σ ^ 2 - ρ - σ - 1) =
      (ρ ^ 3 - ρ ^ 2 - ρ) - (σ ^ 3 - σ ^ 2 - σ) := by ring
  have hzero : (ρ - σ) * (ρ ^ 2 + ρ * σ + σ ^ 2 - ρ - σ - 1) = 0 := by rw [hfac]; linarith
  have hpos : 0 < ρ ^ 2 + ρ * σ + σ ^ 2 - ρ - σ - 1 := by
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h3), sq_nonneg (ρ - 1), sq_nonneg (σ - 1)]
  rcases mul_eq_zero.mp hzero with h | h
  · linarith
  · linarith

theorem exists_tribonacci : ∃ ρ : ℝ, IsTribonacci ρ :=
  ⟨_, rho_isTribonacci⟩

theorem eq_rho {ρ : ℝ} (hρ : IsTribonacci ρ) : ρ = ArithmeticTopology.TribonacciParameter.rho :=
  tribonacci_unique hρ rho_isTribonacci

/-! ## Connectedness classification (`thm:main`) -/

/-- **Connectedness classification** (`thm:main`). For every integer `h ≥ 1`,
the planar core `𝒞_h` is connected if and only if `h = q(q-1)` for an integer
`q ≥ 2`. At every other height `𝒞_h` has at least five connected components
(five points of `𝒞_h` lying in five distinct connected components of `𝒞_h`),
whereas `𝒵_h ∖ {0}` is connected and locally connected at every height. -/
theorem main_theorem (h : ℕ) (hh : 1 ≤ h) :
    (IsConnected (C h) ↔ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) ∧
    ((¬ ∃ q : ℕ, 2 ≤ q ∧ h = q * (q - 1)) →
      ∃ p : Fin 5 → ℂ, (∀ i, p i ∈ C h) ∧
        Function.Injective fun i => connectedComponentIn (C h) (p i)) ∧
    IsConnected (Z h \ {0}) ∧ LocallyConnectedSpace (Z h \ {0} : Set ℂ) :=
  ⟨ArithmeticTopology.ReleaseGate.exact_main_classification h hh,
    ArithmeticTopology.MainComponentBound.nonpronic_five_components h hh,
    ArithmeticTopology.WholeRootConnectedness.nonzero_rootClosure_connected hh,
    ArithmeticTopology.FrameworkExteriorLiteral.nonzero_root_locallyConnected hh⟩

/-! ## Counting connected heights (`cor:count`) -/

/-- **Counting connected heights** (`cor:count`). For every integer `H ≥ 1`
(the formula also holds for `H = 0`, so no hypothesis is needed),
`#{1 ≤ h ≤ H : 𝒞_h is connected} = ⌊(1 + √(4H+1))/2⌋ - 1`, computed in `ℤ`, and
this number differs from `√H` by at most `2` (the `O(1)` of the paper). -/
theorem count (H : ℕ) :
    ((connectedHeights H).card : ℤ) = ⌊(1 + Real.sqrt (4 * (H : ℝ) + 1)) / 2⌋ - 1 ∧
    |((connectedHeights H).card : ℝ) - Real.sqrt H| ≤ 2 := by
  refine ⟨?_, ArithmeticTopology.ConnectedHeightCounting.count_error_bound H⟩
  rw [connectedHeights_eq, ArithmeticTopology.ConnectedHeightCounting.count_formula]
  set x : ℝ := (1 + Real.sqrt (4 * (H : ℝ) + 1)) / 2 with hx
  have hx1 : 1 ≤ x := by
    have : (1 : ℝ) ≤ Real.sqrt (4 * (H : ℝ) + 1) := by
      rw [Real.one_le_sqrt]
      have : (0 : ℝ) ≤ H := Nat.cast_nonneg H
      linarith
    rw [hx]; linarith
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff x |>.mpr hx1
  rw [Nat.cast_sub hfloor, Int.natCast_floor_eq_floor (by linarith), Nat.cast_one]

/-! ## Connected heights (`thm:connected-heights`) -/

/-- **Connected heights (i)** (`thm:connected-heights`). Let `h = q(q-1)` with an integer `q ≥ 2`. If `q ≥ 3`,
then `𝒟_h = 𝒜_h = [1/q, 1)`. If `q = 2`, then `𝒟_2 = {1/2} ∪ [1/ρ, 1)` and
`𝒜_2 = [1/ρ, 1)`. -/
theorem connected_heights_double_zeros (ρ : ℝ) (hρ : IsTribonacci ρ) (q h : ℕ) (hq : 2 ≤ q)
    (hh : h = q * (q - 1)) :
    (3 ≤ q → D h = Ico (q : ℝ)⁻¹ 1 ∧ A h = Ico (q : ℝ)⁻¹ 1) ∧
    (q = 2 → D h = {1 / 2} ∪ Ico ρ⁻¹ 1 ∧ A h = Ico ρ⁻¹ 1) := by
  subst hh
  refine ⟨fun hq3 => ?_, fun hq2 => ?_⟩
  · rw [D_eq, A_eq]
    exact ⟨ArithmeticTopology.PronicDoubleZeroClassification.double_zero_set hq3,
      ArithmeticTopology.PronicDoubleZeroClassification.active_set hq3⟩
  · subst hq2
    rw [D_eq, A_eq, eq_rho hρ]
    exact ⟨ArithmeticTopology.DoubleZeroLiteralBounds.height_two_double_zero_set,
      ArithmeticTopology.HeightTwoActiveTrace.active_set⟩

/-- **Connected heights (ii)** (`thm:connected-heights`). Let `h = q(q-1)` with an integer `q ≥ 2`, and put
`a = q` if `q ≥ 3`, `a = ρ` if `q = 2`. Then `𝒞_h ∩ ℝ = [-a, -1/a] ∪ [1/a, a]`,
and `𝒵_h ∖ (𝒞_h ∪ {0})` consists of the four real intervals
`[-h-1, -a)`, `(-1/a, -1/(h+1)]`, `[1/(h+1), 1/a)`, `(a, h+1]`, which are
nonempty and pairwise disjoint. -/
theorem connected_heights_real_trace (ρ : ℝ) (hρ : IsTribonacci ρ) (q h : ℕ) (hq : 2 ≤ q)
    (hh : h = q * (q - 1)) (a : ℝ) (ha : a = if q = 2 then ρ else (q : ℝ)) :
    {x : ℝ | (x : ℂ) ∈ C h} = Icc (-a) (-a⁻¹) ∪ Icc a⁻¹ a ∧
    Z h \ (C h ∪ {0}) =
      Complex.ofReal '' (Ico (-(h : ℝ) - 1) (-a) ∪ Ioc (-a⁻¹) (-((h : ℝ) + 1)⁻¹) ∪
        Ico ((h : ℝ) + 1)⁻¹ a⁻¹ ∪ Ioc a ((h : ℝ) + 1)) ∧
    ((Ico (-(h : ℝ) - 1) (-a)).Nonempty ∧ (Ioc (-a⁻¹) (-((h : ℝ) + 1)⁻¹)).Nonempty ∧
      (Ico ((h : ℝ) + 1)⁻¹ a⁻¹).Nonempty ∧ (Ioc a ((h : ℝ) + 1)).Nonempty) ∧
    (Disjoint (Ico (-(h : ℝ) - 1) (-a)) (Ioc (-a⁻¹) (-((h : ℝ) + 1)⁻¹)) ∧
      Disjoint (Ico (-(h : ℝ) - 1) (-a)) (Ico ((h : ℝ) + 1)⁻¹ a⁻¹) ∧
      Disjoint (Ico (-(h : ℝ) - 1) (-a)) (Ioc a ((h : ℝ) + 1)) ∧
      Disjoint (Ioc (-a⁻¹) (-((h : ℝ) + 1)⁻¹)) (Ico ((h : ℝ) + 1)⁻¹ a⁻¹) ∧
      Disjoint (Ioc (-a⁻¹) (-((h : ℝ) + 1)⁻¹)) (Ioc a ((h : ℝ) + 1)) ∧
      Disjoint (Ico ((h : ℝ) + 1)⁻¹ a⁻¹) (Ioc a ((h : ℝ) + 1))) := by
  have ha' : a = ArithmeticTopology.ConnectedHeightAttachments.endpoint q := by
    rw [ha, ArithmeticTopology.ConnectedHeightAttachments.endpoint, eq_rho hρ]
  subst hh ha'
  refine ⟨ArithmeticTopology.ConnectedHeightAttachments.real_core_trace hq, ?_,
    ArithmeticTopology.ConnectedHeightAttachments.four_attachments_nonempty hq,
    ArithmeticTopology.FourRealAttachments.pairwise_disjoint
      (ArithmeticTopology.ConnectedHeightAttachments.endpoint_gt_one hq)⟩
  have h4 := ArithmeticTopology.ConnectedHeightAttachments.four_attachments hq
  rw [ArithmeticTopology.FourRealAttachments.intervals, ← Set.union_assoc] at h4
  exact h4

/-- **Connected heights (iii)** (`thm:connected-heights`). Let `h = q(q-1)` with an integer `q ≥ 2`. The core
`𝒞_h` is a locally connected strong deformation retract of `𝒵_h ∖ {0}`. -/
theorem connected_heights_retract (q h : ℕ) (hq : 2 ≤ q) (hh : h = q * (q - 1)) :
    LocallyConnectedSpace (C h) ∧ IsStrongDeformationRetract (C h) (Z h \ {0}) := by
  subst hh
  exact ⟨ArithmeticTopology.ConnectedHeightAttachments.core_locallyConnected hq,
    ArithmeticTopology.ConnectedHeightAttachments.nonzero_strong_deformation hq⟩

/-! ## Three arithmetic thresholds (`root:thm:thresholds`) -/

/-- **Three arithmetic thresholds** (`root:thm:thresholds`). Let `q ≥ 3` be an integer.
1. For `q² ≤ h ≤ q(q+1)`, `min 𝒟_h = 1/(q+1)`.
2. At `h = q²`, this double zero is isolated in `𝒟_h` and is not in `𝒜_h`; thus
   `q + 1 ∉ 𝒞_{q²}` and `1/(q+1) ∉ 𝒞_{q²}`.
3. For `q² + 1 ≤ h ≤ q(q+1)`, `max (𝒞_h ∩ ℝ) = q + 1` and
   `min (𝒞_h ∩ (0, ∞)) = 1/(q+1)`.
4. The core is disconnected for `q² + 1 ≤ h < q(q+1)` and connected at
   `h = q(q+1)`.

`IsLeast S a` (`IsGreatest S a`) says that `a ∈ S` and `a` is a lower (upper) bound
of `S`, i.e. `a = min S` (`a = max S`). -/
theorem thresholds (q : ℕ) (hq : 3 ≤ q) :
    (∀ h : ℕ, q ^ 2 ≤ h → h ≤ q * (q + 1) → IsLeast (D h) ((q : ℝ) + 1)⁻¹) ∧
    (((q : ℝ) + 1)⁻¹ ∈ D (q ^ 2) ∧
      (∃ ε > 0, ∀ r ∈ D (q ^ 2), |r - ((q : ℝ) + 1)⁻¹| < ε → r = ((q : ℝ) + 1)⁻¹) ∧
      ((q : ℝ) + 1)⁻¹ ∉ A (q ^ 2) ∧
      (q : ℂ) + 1 ∉ C (q ^ 2) ∧ ((q : ℂ) + 1)⁻¹ ∉ C (q ^ 2)) ∧
    (∀ h : ℕ, q ^ 2 + 1 ≤ h → h ≤ q * (q + 1) →
      IsGreatest {x : ℝ | (x : ℂ) ∈ C h} ((q : ℝ) + 1) ∧
      IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ C h} ((q : ℝ) + 1)⁻¹) ∧
    (∀ h : ℕ, q ^ 2 + 1 ≤ h → h < q * (q + 1) → ¬ IsConnected (C h)) ∧
    IsConnected (C (q * (q + 1))) := by
  have hq1 : 1 ≤ q := by omega
  have hinact : (q : ℂ) + 1 ∉ C (q ^ 2) := by
    rw [C_eq]; push_cast
    exact ArithmeticTopology.SquareEndpointInactive.endpoint_not_mem_core hq
  have hleast : ∀ h : ℕ, q ^ 2 ≤ h → h ≤ q * (q + 1) → IsLeast (D h) ((q : ℝ) + 1)⁻¹ := by
    intro h hl hu
    rw [D_eq]
    exact ArithmeticTopology.IntegerActivationPlateau.least_double_zero hq hl hu
  refine ⟨hleast, ⟨(hleast (q ^ 2) le_rfl (by nlinarith)).1, ?_, ?_, hinact, ?_⟩, ?_, ?_, ?_⟩
  · rw [D_eq]
    exact ArithmeticTopology.SquareEndpointDoubleZeros.endpoint_isolated hq
  · rintro ⟨-, -, hmem⟩
    apply hinact
    have : ((((q : ℝ) + 1)⁻¹ : ℝ) : ℂ)⁻¹ = (q : ℂ) + 1 := by push_cast; rw [inv_inv]
    rwa [this] at hmem
  · intro hmem
    apply hinact
    rw [C_eq] at hmem ⊢
    exact (ArithmeticTopology.coreClosure_inv_iff _ _).mp hmem
  · intro h hl hu
    have hgr := ArithmeticTopology.IntegerActivationPlateau.greatest_real_core hq hl hu
    refine ⟨hgr, ⟨⟨by positivity, ?_⟩, ?_⟩⟩
    · have hmem : ((((q : ℝ) + 1 : ℝ)) : ℂ) ∈ C h := hgr.1
      rw [C_eq] at hmem ⊢
      have := (ArithmeticTopology.coreClosure_inv_iff _ _).mpr hmem
      push_cast at this ⊢
      exact this
    · rintro x ⟨hx0, hxC⟩
      have hxinv : ((x⁻¹ : ℝ) : ℂ) ∈ C h := by
        rw [C_eq] at hxC ⊢
        push_cast
        exact (ArithmeticTopology.coreClosure_inv_iff _ _).mpr hxC
      have hle : x⁻¹ ≤ (q : ℝ) + 1 := hgr.2 hxinv
      exact inv_le_of_inv_le₀ hx0 hle
  · intro h hl hu
    rw [C_eq]
    exact ArithmeticTopology.ThresholdConnectivity.disconnected_upper_block hl hu
  · rw [C_eq]
    exact ArithmeticTopology.ThresholdConnectivity.connected_upper_endpoint hq1

/-! ## Three heights of an integer (`cor:integer-heights`) -/

/-- The root `p` of `X - p` gives `p ∈ ℛ_h` as soon as `1 ≤ p ≤ h`. -/
theorem natCast_mem_R {p h : ℕ} (hp : 1 ≤ p) (hph : p ≤ h) : (p : ℂ) ∈ R h := by
  refine ⟨Polynomial.X - Polynomial.C (p : ℤ), X_sub_C_ne_zero _, ?_, ?_⟩
  · intro k
    rcases k with _ | _ | k
    · simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, abs_neg, Nat.abs_cast]
      exact_mod_cast hph
    · show |(Polynomial.X - Polynomial.C (p : ℤ)).coeff 1| ≤ (h : ℤ)
      rw [coeff_sub, coeff_X_one, coeff_C, if_neg one_ne_zero, sub_zero, abs_one]
      exact_mod_cast (show 1 ≤ h by omega)
    · simp only [coeff_sub, coeff_X, coeff_C, if_neg (by omega : (k + 1 + 1 : ℕ) ≠ 0),
        if_neg (by omega : (1 : ℕ) ≠ k + 1 + 1), sub_zero, abs_zero]
      positivity
  · simp

/-- **Three heights of an integer** (`cor:integer-heights`). Let `p ≥ 2` be an integer
and `h ≥ 1`. Then `p ∈ 𝒵_h ↔ h ≥ p - 1`; `p ∈ ℛ_h ↔ h ≥ p`; and
`p ∈ 𝒞_h ↔ h ≥ (p-1)² + 1` when `p ≥ 3`, `p ∈ 𝒞_h ↔ h ≥ 3` when `p = 2`. -/
theorem integer_heights (p h : ℕ) (hp : 2 ≤ p) (hh : 1 ≤ h) :
    ((p : ℂ) ∈ Z h ↔ p - 1 ≤ h) ∧
    ((p : ℂ) ∈ R h ↔ p ≤ h) ∧
    (3 ≤ p → ((p : ℂ) ∈ C h ↔ (p - 1) ^ 2 + 1 ≤ h)) ∧
    (p = 2 → ((p : ℂ) ∈ C h ↔ 3 ≤ h)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : 1 < |(p : ℝ)| := by
      rw [Nat.abs_cast]; exact_mod_cast (show 1 < p by omega)
    have key := ArithmeticTopology.RealSlice.exterior_real_root_iff hh hx
    rw [Complex.ofReal_natCast, Nat.abs_cast] at key
    rw [Z_eq, key]
    constructor
    · intro hle
      have : p ≤ h + 1 := by exact_mod_cast hle
      omega
    · intro hle
      have : p ≤ h + 1 := by omega
      exact_mod_cast this
  · constructor
    · intro hR
      have hlt := ArithmeticTopology.Classification.root_norm_lt_height_add_one
        (show (0 : ℤ) ≤ (h : ℤ) by positivity) hR
      rw [Complex.norm_natCast] at hlt
      have : (p : ℝ) < (h : ℝ) + 1 := by exact_mod_cast hlt
      have : p < h + 1 := by exact_mod_cast this
      omega
    · exact natCast_mem_R (by omega)
  · intro hp3
    rw [C_eq]
    exact ArithmeticTopology.IntegerActivationThreshold.integer_mem_core_iff hp3 hh
  · rintro rfl
    rw [C_eq]
    exact_mod_cast ArithmeticTopology.IntegerActivationThreshold.two_mem_core_iff hh

/-! ## Section 5: `thm:complete-active-high` and `tri:thm:double-zeros` -/

/-- **Double zeros at heights `q(q-1)`** (`thm:complete-active-high`). Let
`q ≥ 3` and `h = q(q-1)`. Then `𝒟_h = 𝒜_h = [1/q, 1)` and
`𝒞_h^ext ∩ (1, ∞) = (1, q]`. -/
theorem complete_active_high (q h : ℕ) (hq : 3 ≤ q) (hh : h = q * (q - 1)) :
    D h = Ico (q : ℝ)⁻¹ 1 ∧ A h = Ico (q : ℝ)⁻¹ 1 ∧
    {x : ℝ | 1 < x ∧ (x : ℂ) ∈ Cext h} = Ioc 1 (q : ℝ) := by
  subst hh
  refine ⟨?_, ?_, ?_⟩
  · rw [D_eq]; exact ArithmeticTopology.PronicDoubleZeroClassification.double_zero_set hq
  · rw [A_eq]; exact ArithmeticTopology.PronicDoubleZeroClassification.active_set hq
  · have hq2 : 2 ≤ q := by omega
    have hend : ArithmeticTopology.ConnectedHeightAttachments.endpoint q = q := by
      simp only [ArithmeticTopology.ConnectedHeightAttachments.endpoint,
        if_neg (show q ≠ 2 by omega)]
    ext x
    simp only [mem_setOf_eq, mem_Ioc, Cext, exterior, mem_inter_iff, C_eq]
    constructor
    · rintro ⟨hx, hC, -⟩
      have hx1 : 1 ≤ |x| := by rw [abs_of_pos (by linarith)]; exact hx.le
      have key : (x : ℂ) ∈ ArithmeticTopology.coreClosure ((q * (q - 1) : ℕ) : ℤ) ↔ |x| ≤ q := by
        have := ArithmeticTopology.ConnectedHeightAttachments.exterior_real_core_iff hq2 hx1
        rw [hend] at this
        exact this
      have := key.mp hC
      rw [abs_of_pos (by linarith)] at this
      exact ⟨hx, this⟩
    · rintro ⟨hx, hxq⟩
      have hx1 : 1 ≤ |x| := by rw [abs_of_pos (by linarith)]; exact hx.le
      have key : (x : ℂ) ∈ ArithmeticTopology.coreClosure ((q * (q - 1) : ℕ) : ℤ) ↔ |x| ≤ q := by
        have := ArithmeticTopology.ConnectedHeightAttachments.exterior_real_core_iff hq2 hx1
        rw [hend] at this
        exact this
      refine ⟨hx, key.mpr (by rw [abs_of_pos (by linarith)]; exact hxq), ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hx

/-- **Height two** (`tri:thm:double-zeros`).
`𝒟_2 = {1/2} ∪ [1/ρ, 1)` and `𝒜_2 = [1/ρ, 1)`. -/
theorem height_two (ρ : ℝ) (hρ : IsTribonacci ρ) :
    D 2 = {1 / 2} ∪ Ico ρ⁻¹ 1 ∧ A 2 = Ico ρ⁻¹ 1 :=
  (connected_heights_double_zeros ρ hρ 2 2 le_rfl rfl).2 rfl

end ShortVersion

#print axioms ShortVersion.main_theorem
#print axioms ShortVersion.count
#print axioms ShortVersion.connected_heights_double_zeros
#print axioms ShortVersion.connected_heights_real_trace
#print axioms ShortVersion.connected_heights_retract
#print axioms ShortVersion.thresholds
#print axioms ShortVersion.integer_heights
#print axioms ShortVersion.complete_active_high
#print axioms ShortVersion.height_two
