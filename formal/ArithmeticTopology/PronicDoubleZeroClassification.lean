import ArithmeticTopology.DoubleZeroLiteralBounds
import ArithmeticTopology.PronicClassification
import ArithmeticTopology.HeightSixClassification

/-! Literal arithmetic-family double-zero and active-set classifications. -/
noncomputable section
open Set
namespace ArithmeticTopology.PronicDoubleZeroClassification
open DoubleZeroPersistence

theorem positive_core_interval {q : ℕ} (hq : 3≤q) {r : ℝ}
    (hl : (q : ℝ)⁻¹≤r) (hr : r≤q) :
    (r : ℂ)∈coreClosure ((q*(q-1) : ℕ) : ℤ) := by
  by_cases he : q=3
  · subst q
    simpa using HeightSixTrace.positive_core_interval (by simpa using hl) (by simpa using hr)
  have hc : ((q*(q-1) : ℕ) : ℤ)=(q : ℤ)*((q : ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  rw [hc]
  exact PronicClassification.positive_core_interval (by omega) hl hr

theorem double_zero_iff {q : ℕ} (hq : 3≤q) {r : ℝ} :
    r∈doubleZeroParameters (q*(q-1)) ↔ (q : ℝ)⁻¹≤r ∧ r<1 := by
  constructor
  · intro hr
    exact ⟨DoubleZeroLiteralBounds.pronic_lower_bound (by omega) hr,hr.2.1⟩
  · rintro ⟨hl,hr⟩
    have hqR : (3 : ℝ)≤q := by exact_mod_cast hq
    have hh : 1≤q*(q-1) := by
      have hqm : 1≤q-1 := by omega
      simpa using Nat.mul_le_mul (by omega : 1≤q) hqm
    apply active_subset_double_zero hh
    apply (active_iff_inner_core (q*(q-1)) r).mpr
    exact ⟨lt_of_lt_of_le (inv_pos.mpr (by linarith)) hl,hr,
      positive_core_interval hq hl (by linarith)⟩

theorem double_zero_set {q : ℕ} (hq : 3≤q) :
    doubleZeroParameters (q*(q-1)) = Ico (q : ℝ)⁻¹ 1 := by
  ext r
  exact double_zero_iff hq

theorem active_iff {q : ℕ} (hq : 3≤q) {r : ℝ} :
    r∈activeParameters (q*(q-1)) ↔ (q : ℝ)⁻¹≤r ∧ r<1 := by
  have hh : 1≤q*(q-1) := by
    have hqm : 1≤q-1 := by omega
    simpa using Nat.mul_le_mul (by omega : 1≤q) hqm
  constructor
  · intro hr
    exact (double_zero_iff hq).mp (active_subset_double_zero hh hr)
  · intro hr
    have hqR : (3 : ℝ)≤q := by exact_mod_cast hq
    apply (active_iff_inner_core (q*(q-1)) r).mpr
    exact ⟨lt_of_lt_of_le (inv_pos.mpr (by linarith)) hr.1,hr.2,
      positive_core_interval hq hr.1 (by linarith [hr.2])⟩

theorem active_set {q : ℕ} (hq : 3≤q) :
    activeParameters (q*(q-1)) = Ico (q : ℝ)⁻¹ 1 := by
  ext r
  exact active_iff hq

end ArithmeticTopology.PronicDoubleZeroClassification
#print axioms ArithmeticTopology.PronicDoubleZeroClassification.positive_core_interval
#print axioms ArithmeticTopology.PronicDoubleZeroClassification.double_zero_iff
#print axioms ArithmeticTopology.PronicDoubleZeroClassification.double_zero_set
#print axioms ArithmeticTopology.PronicDoubleZeroClassification.active_iff
#print axioms ArithmeticTopology.PronicDoubleZeroClassification.active_set
