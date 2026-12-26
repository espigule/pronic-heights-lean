import Pronic.MainResults

/-!
# Section 2 of the paper: from polynomials to power series

Propositions 2.1 and 2.3 and Lemma 2.2 in the notation of the paper. Their proofs are in `ArithmeticTopology/*`;
here the parts are put together. The other results of Section 2 are `proposition_2_4` (`Pronic/MainResults.lean`),
`proposition_2_5` (`Pronic/Peano.lean`) and `lemma_2_6`, `lemma_2_7` (`Pronic/DoubleZeros.lean`).
-/

open Set Topology Polynomial
open scoped ComplexConjugate

namespace Pronic

open ArithmeticTopology (rootSet rootClosure coreClosure)

/-- The exterior of the closed unit disk, `X` in the paper. -/
def exterior : Set ℂ := {z | 1 < ‖z‖}

/-- `Σ_h`: the points `c` with `|c| > 1` such that some admissible series vanishes at `1/c`. -/
def SigmaSet (h : ℕ) : Set ℂ := {c | 1 < ‖c‖ ∧ ∃ a, Spec.Admissible h a ∧ Spec.series a c⁻¹ = 0}

/-- The roots of the monic integer polynomials of height at most `h`. -/
def monicR (h : ℕ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p.Monic ∧ Spec.HeightAtMost h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

theorem monicR_eq (h : ℕ) : monicR h = ArithmeticTopology.MonicApproximation.monicRootSet (h : ℤ) := rfl

theorem exists_series_iff {h : ℕ} {w : ℂ} :
    (∃ a, Spec.Admissible h a ∧ Spec.series a w = 0) ↔
      ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧ ArithmeticTopology.RootSeries.integerDigitFunction d w = 0 := by
  constructor
  · rintro ⟨a, ha, h0⟩
    exact ⟨fun k => -a k, fun n => by rw [abs_neg]; exact ha n, by rw [← series_eq_digits]; exact h0⟩
  · rintro ⟨d, hd, h0⟩
    refine ⟨fun k => -d k, fun n => by rw [abs_neg]; exact hd n, ?_⟩
    rw [series_eq_digits]
    simpa only [neg_neg] using h0

/-- **Proposition 2.1.** `Σ_h` is the relative closure in `X` of the roots of the monic integer polynomials of
height at most `h`, and every nonreal zero in the unit disk of an admissible series belongs to `𝒞_h`. -/
theorem proposition_2_1 {h : ℕ} (hh : 1 ≤ h) :
    SigmaSet h = closure (monicR h) ∩ exterior ∧
      ∀ z : ℂ, ‖z‖ < 1 → z.im ≠ 0 → (∃ a, Spec.Admissible h a ∧ Spec.series a z = 0) → z ∈ Spec.C h := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  constructor
  · ext c
    constructor
    · rintro ⟨hc, hs⟩
      exact ⟨(ArithmeticTopology.MonicRootSeries.exterior_monicRootClosure_iff_normalized_series_zero hh' hc).2
        (exists_series_iff.1 hs), hc⟩
    · rintro ⟨hc, hc1⟩
      exact ⟨hc1, exists_series_iff.2
        ((ArithmeticTopology.MonicRootSeries.exterior_monicRootClosure_iff_normalized_series_zero hh' hc1).1 hc)⟩
  · intro z hz hi hs
    obtain ⟨d, hd, h0⟩ := exists_series_iff.1 hs
    exact ArithmeticTopology.DoubleZeroPersistence.nonreal_series_zeros_subset_core hh ⟨hz, hi, d, hd, h0⟩

/-- **Lemma 2.2** (conjugate-pair bound). If a real polynomial with constant coefficient `1` and all other
coefficients of modulus at most `A` has a nonreal zero `z`, then `|z|⁻⁴ ≤ 4 (1 + A²)`. -/
theorem lemma_2_2 (p : ℝ[X]) {A : ℝ} (hA : 0 ≤ A) (hp : p.coeff 0 = 1) (hc : ∀ n, 0 < n → |p.coeff n| ≤ A)
    {z : ℂ} (hz : Polynomial.aeval z p = 0) (hi : z.im ≠ 0) : (‖z‖ ^ 4)⁻¹ ≤ 4 * (1 + A ^ 2) := by
  have h1 := ArithmeticTopology.ConjugatePairBound.normalized_polynomial_two_zero_bound p hp hA hc hz hi
  have h2 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hi (by simp [h])
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  exact h1

theorem rootSet_neg {h : ℕ} {z : ℂ} (hz : z ∈ Spec.Z h) : -z ∈ Spec.Z h := by
  have h1 := image_closure_subset_closure_image (s := Spec.R h) (continuous_neg (G := ℂ)) ⟨z, hz, rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨w, hw, rfl⟩
  exact Cascade.R_neg hw

theorem rootSet_conj {h : ℕ} {z : ℂ} (hz : z ∈ Spec.Z h) : conj z ∈ Spec.Z h := by
  have h1 := image_closure_subset_closure_image (s := Spec.R h) Complex.continuous_conj ⟨z, hz, rfl⟩
  refine closure_mono ?_ h1
  rintro _ ⟨w, hw, rfl⟩
  exact ArithmeticTopology.Classification.rootSet_conj_mem hw

/-- **Proposition 2.3.** The statements of the paper in their order: monic polynomials give the same sets; the
decompositions (2.2) and (2.3); the symmetries; the real slice (2.4); the annulus (2.5); the nonzero root closure
is connected and locally connected. -/
theorem proposition_2_3 {h : ℕ} (hh : 1 ≤ h) :
    (closure (monicR h) = Spec.Z h ∧ closure {z | z ∈ monicR h ∧ z.im ≠ 0} = Spec.C h) ∧
    Spec.Z h \ {0} = SigmaSet h ∪ {z | ‖z‖ = 1} ∪ (fun z => z⁻¹) '' SigmaSet h ∧
    Spec.C h = (Spec.C h ∩ exterior) ∪ {z | ‖z‖ = 1} ∪ (fun z => z⁻¹) '' (Spec.C h ∩ exterior) ∧
    (∀ z ∈ Spec.Z h, conj z ∈ Spec.Z h ∧ -z ∈ Spec.Z h ∧ z⁻¹ ∈ Spec.Z h) ∧
    (∀ z ∈ Spec.C h, conj z ∈ Spec.C h ∧ -z ∈ Spec.C h ∧ z⁻¹ ∈ Spec.C h) ∧
    {x : ℝ | (x : ℂ) ∈ Spec.Z h} = {0} ∪ Icc (-(h : ℝ) - 1) (-((h : ℝ) + 1)⁻¹) ∪ Icc ((h : ℝ) + 1)⁻¹ (h + 1) ∧
    {z : ℂ | ((h : ℝ) + 1)⁻¹ < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < (h : ℝ) + 1} ⊆ interior (Spec.C h) ∧
    IsConnected (Spec.Z h \ {0}) ∧ LocallyConnectedSpace (Spec.Z h \ {0} : Set ℂ) := by
  have hh' : (1 : ℤ) ≤ h := by exact_mod_cast hh
  have hmon : closure (monicR h) = Spec.Z h := ArithmeticTopology.Annulus.whole_plane_monicRootClosure_eq hh
  have hSig : SigmaSet h = Spec.Z h ∩ exterior := by rw [(proposition_2_1 hh).1, hmon]
  have hC0 : (0 : ℂ) ∉ Spec.C h := ArithmeticTopology.Classification.zero_not_mem_core (Int.natCast_nonneg h)
  -- the decomposition of a set that is invariant under inversion and contains the unit circle
  have key : ∀ S : Set ℂ, (∀ z ∈ S, z⁻¹ ∈ S) → {z : ℂ | ‖z‖ = 1} ⊆ S → (0 : ℂ) ∉ S →
      S = (S ∩ exterior) ∪ {z | ‖z‖ = 1} ∪ (fun z => z⁻¹) '' (S ∩ exterior) := by
    intro S hinv hT h0
    ext z
    constructor
    · intro hz
      have hz0 : z ≠ 0 := fun h => h0 (h ▸ hz)
      rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
      · refine Or.inr ⟨z⁻¹, ⟨hinv z hz, ?_⟩, inv_inv z⟩
        show 1 < ‖z⁻¹‖
        rw [norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 h1
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl ⟨hz, h1⟩)
    · rintro ((hz | hz) | ⟨w, hw, rfl⟩)
      · exact hz.1
      · exact hT hz
      · exact hinv w hw.1
  have hZinv : ∀ z ∈ Spec.Z h, z⁻¹ ∈ Spec.Z h := fun z hz =>
    (ArithmeticTopology.rootClosure_inv_iff (h : ℤ) z).2 hz
  have hCinv : ∀ z ∈ Spec.C h, z⁻¹ ∈ Spec.C h := fun z hz =>
    (ArithmeticTopology.coreClosure_inv_iff (h : ℤ) z).2 hz
  refine ⟨⟨hmon, ArithmeticTopology.Annulus.whole_plane_monicCoreClosure_eq hh⟩, ?_, ?_, fun z hz =>
    ⟨rootSet_conj hz, rootSet_neg hz, hZinv z hz⟩, fun z hz =>
    ⟨ArithmeticTopology.Classification.core_conj_mem hz, Cascade.C_neg hz, hCinv z hz⟩, ?_, fun z hz =>
    core_annulus hh hz.1 hz.2, nonzero_root_closure hh⟩
  · have h1 := key (Spec.Z h \ {0}) (fun z hz => ⟨hZinv z hz.1, inv_ne_zero hz.2⟩) (fun z hz =>
      ⟨ArithmeticTopology.GeometricInputs.unit_circle_subset_rootClosure hh' hz, fun h => by
        rw [mem_singleton_iff.1 h] at hz; simp at hz⟩) (fun h => h.2 rfl)
    have h2 : (Spec.Z h \ {0}) ∩ exterior = SigmaSet h := by
      rw [hSig]
      ext z
      refine ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, fun h0 => ?_⟩, hz.2⟩⟩
      have h3 : 1 < ‖z‖ := hz.2
      rw [mem_singleton_iff.1 h0, norm_zero] at h3
      linarith
    rwa [h2] at h1
  · exact key (Spec.C h) hCinv
      (fun z hz => ArithmeticTopology.GeometricInputs.unit_circle_subset_coreClosure hh' hz) hC0
  · ext x
    have hpos : (0 : ℝ) < ((h : ℝ) + 1)⁻¹ := by positivity
    show (x : ℂ) ∈ Spec.Z h ↔ (x = 0 ∨ (-(h : ℝ) - 1 ≤ x ∧ x ≤ -((h : ℝ) + 1)⁻¹)) ∨
      (((h : ℝ) + 1)⁻¹ ≤ x ∧ x ≤ (h : ℝ) + 1)
    rw [real_slice hh]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h1)
      · rcases abs_cases x with ⟨h3, -⟩ | ⟨h3, -⟩
        · rw [h3] at h1 h2; exact Or.inr ⟨h1, h2⟩
        · rw [h3] at h1 h2; exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
    · rintro ((h1 | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl h1
      · rw [abs_of_neg (by linarith)]; exact Or.inr ⟨by linarith, by linarith⟩
      · rw [abs_of_pos (by linarith)]; exact Or.inr ⟨h1, h2⟩

end Pronic
