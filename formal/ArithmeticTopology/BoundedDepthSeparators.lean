import ArithmeticTopology.BoundedDepthGeometry
import ArithmeticTopology.BoundedArcDepths
import ArithmeticTopology.DepthHeightMonotonicity
import ArithmeticTopology.FiniteBoundedRightSeparators
import ArithmeticTopology.UniformBoundedSeparators

noncomputable section
open Set
namespace ArithmeticTopology.BoundedDepthSeparators
open BarrierFamilies DepthHeightMonotonicity
open BoundedUniformPrefix BoundedUniformModel BoundedUniformGuards BoundedResidueGuards
open UniformBoundedSeparators

theorem bounded_nat {q : ℕ} (hq : 22≤q) {h : ℤ}
    (hl : (q:ℤ)^2-2≤h) (hu : h≤(q:ℤ)^2) : RightDepthArcs.HasRightArcsWith h 4 (CertifiedDepth h.toNat 6) := by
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
  apply BoundedDepthGeometry.of_arcs hh hqr hC0 hC1
    (v := v) ?_ ?_ ?_ ha hb hv
  · intro w hw c hx hT
    refine ⟨fun hc=>?_,?_⟩
    · exact left_excluded hq hw.1 hw.2 hx hT (coreClosure_mono hu hc)
    · apply certified_mono_height (H:=q^2) (by exact_mod_cast (Int.toNat_le_toNat hu))
      exact BoundedArcDepths.left_depth hq hw.1 hw.2 hx hT
  · intro v hv c hx hT
    refine ⟨fun hc=>?_,?_⟩
    · exact top_excluded hq hv.1 hv.2 hx hT (coreClosure_mono hu hc)
    · apply certified_mono_height (H:=q^2) (by exact_mod_cast (Int.toNat_le_toNat hu))
      exact BoundedArcDepths.top_depth hq hv.1 hv.2 hx hT
  · intro w hw c hx hT
    refine ⟨fun hc=>?_,?_⟩
    · exact right_excluded hq hw.1 hw.2 hx hT (coreClosure_mono hu hc)
    · apply certified_mono_height (H:=q^2) (by exact_mod_cast (Int.toNat_le_toNat hu))
      exact BoundedArcDepths.right_depth hq hw.1 hw.2 hx hT

theorem bounded_large (h q : ℤ) (hq : 22≤q) (hl : q^2-2≤h) (hu : h≤q^2) :
    RightDepthArcs.HasRightArcsWith h 4 (CertifiedDepth h.toNat 6) := by
  have hc : (q.toNat:ℤ)=q := Int.toNat_of_nonneg (by omega)
  have hqn : 22≤q.toNat := by omega
  apply bounded_nat hqn
  · simpa only [hc] using hl
  · simpa only [hc] using hu

end ArithmeticTopology.BoundedDepthSeparators
#print axioms ArithmeticTopology.BoundedDepthSeparators.bounded_nat
#print axioms ArithmeticTopology.BoundedDepthSeparators.bounded_large
