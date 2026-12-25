import ArithmeticTopology.BoundedRightGeometry
import ArithmeticTopology.FiniteBoundedRightSeparators
import ArithmeticTopology.UniformBoundedSeparators

noncomputable section
open Set
namespace ArithmeticTopology.UniformBoundedRightSeparators
open BoundedUniformPrefix BoundedUniformModel BoundedUniformGuards BoundedResidueGuards
open UniformBoundedSeparators

theorem bounded_nat {q : ℕ} (hq : 22≤q) {h : ℤ}
    (hl : (q:ℤ)^2-2≤h) (hu : h≤(q:ℤ)^2) : RightCoreSeparator.HasRightSeparator h := by
  have hqz : (22:ℤ)≤q := by exact_mod_cast hq
  have hh : 1≤h := by nlinarith [sq_nonneg ((q:ℤ)-22)]
  have hqr : (22:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hC0,hC1⟩ := residue_bounds (q:ℤ)
  have hwitness : ∃ v : ℝ, (X q v 0:ℂ)∈coreClosure h ∧
      -residue q+1/16<v ∧ v<17/16 := by
    by_cases hq40 : 40≤q
    · obtain ⟨v,hv,ha,hb⟩ := UniformBoundedWitnessFamily.large_witness hq40
      exact ⟨v,coreClosure_mono (by omega) (interior_subset hv),ha,hb⟩
    · obtain ⟨v,hv,ha,hb⟩ := FiniteUniformWitnessGeometry.finite_witness hqz
        (show (q:ℤ)≤39 by exact_mod_cast (show q≤39 by omega)) (residue_floor (q:ℤ))
      exact ⟨v,coreClosure_mono hl (interior_subset hv),ha,hb⟩
  obtain ⟨v,hv,ha,hb⟩ := hwitness
  apply BoundedRightGeometry.right_separator_of_arcs hh hqr hC0 hC1
    (v := v) ?_ ?_ ?_ ha hb hv
  · intro w hw c hx hT hc
    exact left_excluded hq hw.1 hw.2 hx hT (coreClosure_mono hu hc)
  · intro v hv c hx hT hc
    exact top_excluded hq hv.1 hv.2 hx hT (coreClosure_mono hu hc)
  · intro w hw c hx hT hc
    exact right_excluded hq hw.1 hw.2 hx hT (coreClosure_mono hu hc)

theorem bounded_large (h q : ℤ) (hq : 22≤q) (hl : q^2-2≤h) (hu : h≤q^2) :
    RightCoreSeparator.HasRightSeparator h := by
  have hc : (q.toNat:ℤ)=q := Int.toNat_of_nonneg (by omega)
  have hqn : 22≤q.toNat := by omega
  apply bounded_nat hqn
  · simpa only [hc] using hl
  · simpa only [hc] using hu

/-- The complete bounded field of the main classification's separator input. -/
theorem bounded_family (h q : ℤ) (hq : 5≤q) (hl : q^2-2≤h) (hu : h≤q^2) :
    RightCoreSeparator.HasRightSeparator h := by
  by_cases hq22 : 22≤q
  · exact bounded_large h q hq22 hl hu
  · exact FiniteBoundedRightSeparators.bounded_family_five_to_twenty_one h q hq (by omega) hl hu

end ArithmeticTopology.UniformBoundedRightSeparators
#print axioms ArithmeticTopology.UniformBoundedRightSeparators.bounded_nat
#print axioms ArithmeticTopology.UniformBoundedRightSeparators.bounded_large
#print axioms ArithmeticTopology.UniformBoundedRightSeparators.bounded_family
