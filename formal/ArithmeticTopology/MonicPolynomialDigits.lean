import ArithmeticTopology.MonicApproximation

noncomputable section
open Polynomial Finset

namespace ArithmeticTopology.MonicApproximation

/-- The negated nonconstant reciprocal coefficients give the digit expansion of
one at every nonzero root of a monic integer polynomial. -/
theorem monic_polynomial_root_hasSum_digits {h : ℤ} {p : ℤ[X]}
    (hp : p.Monic) (hh : HeightBound h p) {c : ℂ} (hc : c ≠ 0)
    (hroot : p.eval₂ (Int.castRingHom ℂ) c = 0) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  let d : ℕ → ℤ := fun n => -p.reverse.coeff (n+1)
  refine ⟨d, ?_, ?_⟩
  · intro n
    simpa only [d, abs_neg] using heightBound_reverse hh (n+1)
  have hconstant : p.reverse.coeff 0 = 1 := by
    rw [coeff_zero_reverse, hp.leadingCoeff]
  have hrev : p.reverse.eval₂ (Int.castRingHom ℂ) c⁻¹ = 0 :=
    (reciprocal_root_iff p hc).mpr hroot
  have hsum : HasSum (fun n => (p.reverse.coeff n : ℂ) * (c⁻¹)^n) 0 := by
    rw [eval₂_eq_sum_range] at hrev
    rw [← hrev]
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    have hdegree : p.reverse.natDegree + 1 ≤ n := by simpa using hn
    have hz : p.reverse.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hz]
  have htail := (hasSum_nat_add_iff' 1).mpr hsum
  simpa [hconstant, d, neg_mul] using htail.neg

/-- Every nonzero exact monic root has a bounded integer digit series summing
to one in its reciprocal coordinate. -/
theorem monicRootSet_hasSum_digits {h : ℤ} {c : ℂ}
    (hroot : c ∈ monicRootSet h) (hc : c ≠ 0) :
    ∃ d : ℕ → ℤ, (∀ n, |d n| ≤ h) ∧
      HasSum (fun n => (d n : ℂ) * (c⁻¹)^(n+1)) 1 := by
  obtain ⟨p, hp, hh, hz⟩ := hroot
  exact monic_polynomial_root_hasSum_digits hp hh hc hz

end ArithmeticTopology.MonicApproximation

#print axioms ArithmeticTopology.MonicApproximation.monic_polynomial_root_hasSum_digits
#print axioms ArithmeticTopology.MonicApproximation.monicRootSet_hasSum_digits
