import ArithmeticTopology.ConjugatePairBound
import ArithmeticTopology.RealSlice

/-!
# Monic reduction from the normalized-series annulus

Unit leading coefficients can be normalized without changing any root or
coefficient bound. This proves the entire height-one result unconditionally.
For general height, the only geometric input is the explicitly stated
normalized-series annulus. No full monic-reduction or closure equality is
assumed.
-/
noncomputable section
open Polynomial Set
namespace ArithmeticTopology.MonicReduction
open MonicApproximation

/-- Negating a polynomial preserves its actual coefficient bound. -/
theorem heightBound_neg {h : ℤ} {p : ℤ[X]} (hb : HeightBound h p) :
    HeightBound h (-p) := by
  intro n
  simpa only [coeff_neg, abs_neg] using hb n

/-- A leading coefficient of absolute value one gives an exact monic root
witness at the unchanged height. -/
theorem root_mem_monic_of_abs_leading_eq_one {h : ℤ} {p : ℤ[X]} {z : ℂ}
    (hb : HeightBound h p) (hk : |p.leadingCoeff| = 1)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) : z ∈ monicRootSet h := by
  rcases le_total 0 p.leadingCoeff with hpos | hneg
  · refine ⟨p, ?_, hb, hz⟩
    change p.leadingCoeff = 1
    simpa only [abs_of_nonneg hpos] using hk
  · refine ⟨-p, ?_, heightBound_neg hb, ?_⟩
    · change (-p).leadingCoeff = 1
      rw [leadingCoeff_neg]
      simpa only [abs_of_nonpos hneg] using hk
    · simp only [eval₂_neg, hz, neg_zero]

/-- At height one, every nonzero polynomial has unit leading coefficient. -/
theorem height_one_abs_leading_eq_one {p : ℤ[X]} (hp : p ≠ 0)
    (hb : HeightBound 1 p) : |p.leadingCoeff| = 1 := by
  have hn : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have ha : 0 < |p.leadingCoeff| := abs_pos.mpr hn
  have hu := hb p.natDegree
  change |p.leadingCoeff| ≤ 1 at hu
  omega

/-- Exact monic and unrestricted root sets coincide at height one. -/
theorem height_one_monicRootSet_eq : monicRootSet 1 = rootSet 1 := by
  apply Set.Subset.antisymm (monicRootSet_subset_rootSet 1)
  rintro z ⟨p, hp, hb, hz⟩
  exact root_mem_monic_of_abs_leading_eq_one hb (height_one_abs_leading_eq_one hp hb) hz

/-- The height-one full root-closure equality needs no annulus input. -/
theorem height_one_monicRootClosure_eq : monicRootClosure 1 = rootClosure 1 := by
  unfold monicRootClosure rootClosure
  rw [height_one_monicRootSet_eq]

/-- The height-one nonreal-root closure equality also holds on the whole plane. -/
theorem height_one_monicCoreClosure_eq : monicCoreClosure 1 = coreClosure 1 := by
  unfold monicCoreClosure coreClosure monicNonrealRootSet nonrealRootSet
  rw [height_one_monicRootSet_eq]

/-- The sole geometric input to the general monic reduction: every point
of the strict exterior annulus has a normalized bounded-integer series.
The square-radius form is exactly equivalent to |z|<sqrt(h+1). -/
def NormalizedSeriesAnnulus (h : ℕ) : Prop :=
  ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ ^ 2 < (h : ℝ) + 1 →
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
      HasSum (fun n => (d n : ℂ) * (z⁻¹) ^ (n + 1)) 1

/-- Every actual bounded-height root has monic approximations, conditional
only on the normalized-series annulus. -/
theorem rootSet_subset_monicRootClosure_of_annulus {h : ℕ} (hh : 1 ≤ h)
    (hannulus : NormalizedSeriesAnnulus h) :
    rootSet (h : ℤ) ⊆ monicRootClosure (h : ℤ) := by
  intro z hz
  have hhZ : (1 : ℤ) ≤ h := by exact_mod_cast hh
  by_cases hd : ‖z‖ ≤ 1
  · have hclosed : z ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hd
    have hc : z ∈ monicRootClosure (h : ℤ) ∩ Metric.closedBall (0 : ℂ) 1 := by
      rw [MonicBoundary.monic_rootClosure_eq_closedDisk hhZ]
      exact ⟨subset_closure hz, hclosed⟩
    exact hc.1
  have hext : 1 < ‖z‖ := lt_of_not_ge hd
  by_cases him : z.im = 0
  · have hre : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
    rw [← hre]
    exact (RealSlice.real_monic_iff_root hh z.re).mpr (by rw [hre]; exact subset_closure hz)
  obtain ⟨p, hp, hb, hzero⟩ := hz
  by_cases hk : |p.leadingCoeff| = 1
  · exact subset_closure (root_mem_monic_of_abs_leading_eq_one hb hk hzero)
  have ha : 0 < |p.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
  have hk2 : 2 ≤ |p.leadingCoeff| := by omega
  have hbound := hb p.natDegree
  change |p.leadingCoeff| ≤ (h : ℤ) at hbound
  have hheight : (2 : ℤ) ≤ h := hk2.trans hbound
  have hrad : ‖z‖ ^ 2 < (h : ℝ) + 1 := by
    simpa only [Int.cast_natCast] using
      ConjugatePairBound.integer_nonmonic_root_norm_sq_lt hheight hb hk2 hzero him
  exact (MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits hhZ hext).mpr
    (hannulus z hext hrad)

/-- Whole-plane equality of the actual full root closures follows from the
normalized-series annulus, with no further geometric assumptions. -/
theorem monicRootClosure_eq_of_annulus {h : ℕ} (hh : 1 ≤ h)
    (hannulus : NormalizedSeriesAnnulus h) :
    monicRootClosure (h : ℤ) = rootClosure (h : ℤ) := by
  apply Set.Subset.antisymm (monicRootClosure_subset_rootClosure (h : ℤ))
  exact closure_minimal (rootSet_subset_monicRootClosure_of_annulus hh hannulus) isClosed_closure

/-- The same single annulus input gives whole-plane equality of the closures
of nonreal roots, including real accumulation points. -/
theorem monicCoreClosure_eq_of_annulus {h : ℕ} (hh : 1 ≤ h)
    (hannulus : NormalizedSeriesAnnulus h) :
    monicCoreClosure (h : ℤ) = coreClosure (h : ℤ) := by
  apply Set.Subset.antisymm (monicCoreClosure_subset_coreClosure (h : ℤ))
  apply closure_minimal _ isClosed_closure
  intro z hz
  exact nonreal_monicRootClosure_mem_monicCoreClosure
    (rootSet_subset_monicRootClosure_of_annulus hh hannulus hz.1) hz.2

/-- Under the explicit annulus input, the exterior unrestricted closure has
exactly the same normalized-series characterization as the monic closure. -/
theorem exterior_rootClosure_iff_hasSum_digits_of_annulus {h : ℕ} (hh : 1 ≤ h)
    (hannulus : NormalizedSeriesAnnulus h) {z : ℂ} (hz : 1 < ‖z‖) :
    z ∈ rootClosure (h : ℤ) ↔
      ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ (h : ℤ)) ∧
        HasSum (fun n => (d n : ℂ) * (z⁻¹) ^ (n + 1)) 1 := by
  rw [← monicRootClosure_eq_of_annulus hh hannulus]
  exact MonicRootSeries.exterior_monicRootClosure_iff_hasSum_digits
    (by exact_mod_cast hh) hz

end ArithmeticTopology.MonicReduction

#print axioms ArithmeticTopology.MonicReduction.heightBound_neg
#print axioms ArithmeticTopology.MonicReduction.root_mem_monic_of_abs_leading_eq_one
#print axioms ArithmeticTopology.MonicReduction.height_one_abs_leading_eq_one
#print axioms ArithmeticTopology.MonicReduction.height_one_monicRootSet_eq
#print axioms ArithmeticTopology.MonicReduction.height_one_monicRootClosure_eq
#print axioms ArithmeticTopology.MonicReduction.height_one_monicCoreClosure_eq
#print axioms ArithmeticTopology.MonicReduction.rootSet_subset_monicRootClosure_of_annulus
#print axioms ArithmeticTopology.MonicReduction.monicRootClosure_eq_of_annulus
#print axioms ArithmeticTopology.MonicReduction.monicCoreClosure_eq_of_annulus
#print axioms ArithmeticTopology.MonicReduction.exterior_rootClosure_iff_hasSum_digits_of_annulus
