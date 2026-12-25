import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Reciprocal symmetry for bounded-height integer polynomial roots

This module formalizes the inversion subclaims of Proposition
`prop:global-monic-reduction`. It does not formalize the monic reduction,
series correspondence, radius bounds, or the classification of components.

`rootSet` permits any nonzero polynomial; `root_witness_nonconstant` proves
that every witness actually has positive degree, so this is exactly the
manuscript's family of nonconstant integer polynomials.
-/

noncomputable section
open Polynomial Set

namespace ArithmeticTopology

/-- Maximum-coefficient height bound, including the zero coefficients. -/
def HeightBound (h : ℤ) (p : ℤ[X]) : Prop := ∀ k : ℕ, |p.coeff k| ≤ h

/-- Roots of nonzero integer polynomials satisfying the coefficient bound. -/
def rootSet (h : ℤ) : Set ℂ :=
  {z | ∃ p : ℤ[X], p ≠ 0 ∧ HeightBound h p ∧ p.eval₂ (Int.castRingHom ℂ) z = 0}

/-- The non-real part of the root set. -/
def nonrealRootSet (h : ℤ) : Set ℂ := {z | z ∈ rootSet h ∧ z.im ≠ 0}

/-- The full root closure in the complex plane. -/
def rootClosure (h : ℤ) : Set ℂ := closure (rootSet h)

/-- The closure in the complex plane of the non-real polynomial roots. -/
def coreClosure (h : ℤ) : Set ℂ := closure (nonrealRootSet h)

/-- Constants cannot witness membership in `rootSet`. -/
theorem root_witness_nonconstant {p : ℤ[X]} {z : ℂ} (hp : p ≠ 0)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) : 0 < p.natDegree := by
  apply Polynomial.natDegree_pos_of_eval₂_root hp (Int.castRingHom ℂ) hz
  intro a ha
  simpa using ha

/-- Coefficient bounds are monotone in the permitted height. -/
theorem heightBound_mono {g h : ℤ} (hgh : g ≤ h) {p : ℤ[X]}
    (hp : HeightBound g p) : HeightBound h p :=
  fun k => (hp k).trans hgh

/-- Exact root sets are nested as the height increases. -/
theorem rootSet_mono {g h : ℤ} (hgh : g ≤ h) : rootSet g ⊆ rootSet h := by
  rintro z ⟨p, hp, hb, hr⟩
  exact ⟨p, hp, heightBound_mono hgh hb, hr⟩

/-- Non-real root sets are nested as the height increases. -/
theorem nonrealRootSet_mono {g h : ℤ} (hgh : g ≤ h) :
    nonrealRootSet g ⊆ nonrealRootSet h := by
  intro z hz
  exact ⟨rootSet_mono hgh hz.1, hz.2⟩

/-- The full root closures are nested as the height increases. -/
theorem rootClosure_mono {g h : ℤ} (hgh : g ≤ h) :
    rootClosure g ⊆ rootClosure h := closure_mono (rootSet_mono hgh)

/-- The non-real root closures are nested as the height increases. -/
theorem coreClosure_mono {g h : ℤ} (hgh : g ≤ h) :
    coreClosure g ⊆ coreClosure h := closure_mono (nonrealRootSet_mono hgh)

/-- Reversal preserves the bound on every integer coefficient. -/
theorem heightBound_reverse {h : ℤ} {p : ℤ[X]} (hp : HeightBound h p) :
    HeightBound h p.reverse := by
  intro k
  rw [Polynomial.coeff_reverse]
  exact hp _

/-- Reversal preserves nonzeroness, even if the constant coefficient vanishes. -/
theorem reverse_nonzero {p : ℤ[X]} (hp : p ≠ 0) : p.reverse ≠ 0 := by
  intro hr
  exact hp (Polynomial.reverse_eq_zero.mp hr)

/-- The exact reciprocal evaluation formula for integer polynomials. -/
theorem reciprocal_evaluation (p : ℤ[X]) {z : ℂ} (hz : z ≠ 0) :
    p.reverse.eval₂ (Int.castRingHom ℂ) z⁻¹ * z ^ p.natDegree =
      p.eval₂ (Int.castRingHom ℂ) z := by
  letI : Invertible z := invertibleOfNonzero hz
  simpa only [invOf_eq_inv] using
    Polynomial.eval₂_reverse_mul_pow (Int.castRingHom ℂ) z p

/-- The reciprocal-root equivalence, including polynomials with zero constant term. -/
theorem reciprocal_root_iff (p : ℤ[X]) {z : ℂ} (hz : z ≠ 0) :
    p.reverse.eval₂ (Int.castRingHom ℂ) z⁻¹ = 0 ↔
      p.eval₂ (Int.castRingHom ℂ) z = 0 := by
  letI : Invertible z := invertibleOfNonzero hz
  simpa only [invOf_eq_inv] using
    Polynomial.eval₂_reverse_eq_zero_iff (Int.castRingHom ℂ) z p

/-- Every bounded-height polynomial root has a bounded-height reciprocal witness. -/
theorem rootSet_inv_mem {h : ℤ} {z : ℂ} (hz : z ∈ rootSet h) :
    z⁻¹ ∈ rootSet h := by
  by_cases hz0 : z = 0
  · simpa only [hz0, inv_zero] using hz
  · obtain ⟨p, hp, hb, hr⟩ := hz
    exact ⟨p.reverse, reverse_nonzero hp, heightBound_reverse hb,
      (reciprocal_root_iff p hz0).mpr hr⟩

/-- Inversion symmetry of the exact polynomial-root set at every height. -/
theorem rootSet_inv_iff (h : ℤ) (z : ℂ) : z⁻¹ ∈ rootSet h ↔ z ∈ rootSet h := by
  constructor
  · intro hz
    simpa only [inv_inv] using rootSet_inv_mem hz
  · exact rootSet_inv_mem

/-- A non-real complex number has a non-real reciprocal. -/
theorem reciprocal_nonreal {z : ℂ} (hz : z.im ≠ 0) : z⁻¹.im ≠ 0 := by
  rw [Complex.inv_im]
  apply div_ne_zero (neg_ne_zero.mpr hz)
  intro hnorm
  have hz0 : z = 0 := Complex.normSq_eq_zero.mp hnorm
  exact hz (by simp [hz0])

/-- Inversion symmetry preserves the non-real part of the exact root set. -/
theorem nonrealRootSet_inv_mem {h : ℤ} {z : ℂ} (hz : z ∈ nonrealRootSet h) :
    z⁻¹ ∈ nonrealRootSet h :=
  ⟨rootSet_inv_mem hz.1, reciprocal_nonreal hz.2⟩

/-- Inversion symmetry of non-real polynomial roots at every height. -/
theorem nonrealRootSet_inv_iff (h : ℤ) (z : ℂ) :
    z⁻¹ ∈ nonrealRootSet h ↔ z ∈ nonrealRootSet h := by
  constructor
  · intro hz
    simpa only [inv_inv] using nonrealRootSet_inv_mem hz
  · exact nonrealRootSet_inv_mem

/-- A reciprocal-invariant complex set has a reciprocal-invariant closure.
Continuity is used only away from zero; zero itself is fixed by inversion. -/
theorem closure_inv_mem {s : Set ℂ} (hs : ∀ z ∈ s, z⁻¹ ∈ s)
    {z : ℂ} (hz : z ∈ closure s) : z⁻¹ ∈ closure s := by
  by_cases hz0 : z = 0
  · simpa only [hz0, inv_zero] using hz
  · have hcont : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_inv₀ hz0
    have himage : (fun w : ℂ => w⁻¹) '' s ⊆ s := by
      rintro _ ⟨w, hw, rfl⟩
      exact hs w hw
    exact closure_mono himage (mem_closure_image hcont hz)

/-- Reciprocal invariance of the whole-plane root closure. -/
theorem rootClosure_inv_iff (h : ℤ) (z : ℂ) :
    z⁻¹ ∈ rootClosure h ↔ z ∈ rootClosure h := by
  have hstep {w : ℂ} (hw : w ∈ rootClosure h) : w⁻¹ ∈ rootClosure h :=
    closure_inv_mem (fun _ => rootSet_inv_mem) hw
  constructor
  · intro hz
    simpa only [inv_inv] using hstep hz
  · exact hstep

/-- Reciprocal invariance of the closure of the non-real polynomial roots. -/
theorem coreClosure_inv_iff (h : ℤ) (z : ℂ) :
    z⁻¹ ∈ coreClosure h ↔ z ∈ coreClosure h := by
  have hstep {w : ℂ} (hw : w ∈ coreClosure h) : w⁻¹ ∈ coreClosure h :=
    closure_inv_mem (fun _ => nonrealRootSet_inv_mem) hw
  constructor
  · intro hz
    simpa only [inv_inv] using hstep hz
  · exact hstep

end ArithmeticTopology

#print axioms ArithmeticTopology.root_witness_nonconstant
#print axioms ArithmeticTopology.heightBound_reverse
#print axioms ArithmeticTopology.reverse_nonzero
#print axioms ArithmeticTopology.reciprocal_evaluation
#print axioms ArithmeticTopology.reciprocal_root_iff
#print axioms ArithmeticTopology.rootSet_inv_mem
#print axioms ArithmeticTopology.rootSet_inv_iff
#print axioms ArithmeticTopology.reciprocal_nonreal
#print axioms ArithmeticTopology.nonrealRootSet_inv_mem
#print axioms ArithmeticTopology.nonrealRootSet_inv_iff
#print axioms ArithmeticTopology.closure_inv_mem
#print axioms ArithmeticTopology.rootClosure_inv_iff
#print axioms ArithmeticTopology.coreClosure_inv_iff
#print axioms ArithmeticTopology.heightBound_mono
#print axioms ArithmeticTopology.rootSet_mono
#print axioms ArithmeticTopology.nonrealRootSet_mono
#print axioms ArithmeticTopology.rootClosure_mono
#print axioms ArithmeticTopology.coreClosure_mono
