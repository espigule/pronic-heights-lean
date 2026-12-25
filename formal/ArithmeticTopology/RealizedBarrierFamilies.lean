import ArithmeticTopology.BarrierClopenPieces

noncomputable section
open Set
namespace ArithmeticTopology.RealizedBarrierFamilies
open AlgebraicArcs BarrierFamilies BarrierClopenPieces AntennaDeformation

/-- All numerical, algebraic, and certificate facts about the two exact lists
that cover the reflected and reciprocal frontier of this particular open set. -/
def FamilyAt (h:ℤ) (E G:ℕ) (extra:ℂ→Prop) (u:Set ℂ) (outer whole:List Arc) : Prop :=
  IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧ u⊆{z:ℂ|1<z.re} ∧
  (∃z∈coreClosure h,z∈u) ∧ outer.length≤E ∧ whole.length≤G ∧
  (∀a∈outer,HasDegree a 2) ∧ (∀a∈whole,HasDegree a 4) ∧
  (∀a∈outer,∀z∈trace a,z∉coreClosure h ∧ extra z) ∧
  (∀a∈whole,∀z∈trace a,z∉coreClosure h ∧ extra z) ∧
  (∀z∈frontier u,Covered outer z ∧ Covered outer (-z) ∧
    Covered whole z ∧ Covered whole (-z) ∧ Covered whole z⁻¹ ∧ Covered whole (-(z⁻¹)))

/-- The explicit three and five pieces are built from the very same u whose
boundary is covered by the counted certified algebraic arcs. -/
def HasRealizedFamily (h:ℤ) (E G:ℕ) (extra:ℂ→Prop) : Prop :=
  ∃u:Set ℂ,∃outer whole:List Arc, FamilyAt h E G extra u outer whole ∧
    IsPartition (exteriorPieces (exteriorCore h) u) ∧
    IsPartition (globalPieces (coreClosure h) u)

theorem partitions {h:ℕ} (hh:1≤h) {u:Set ℂ} (hu:IsOpen u)
    (hf:Disjoint (frontier u) (coreClosure (h:ℤ))) (hur:u⊆{z:ℂ|1<z.re})
    {z:ℂ} (hz:z∈coreClosure (h:ℤ)) (hzu:z∈u) :
    IsPartition (exteriorPieces (exteriorCore (h:ℤ)) u) ∧
    IsPartition (globalPieces (coreClosure (h:ℤ)) u) := by
  constructor
  · let c:ℂ:=(4/3:ℂ)*Complex.I
    have hcn:‖c‖=(4/3:ℝ):=by simp [c,norm_mul]
    have hcr:c.re=0:=by norm_num [c]
    have hc:c∈exteriorCore (h:ℤ):=by
      refine ⟨interior_subset (WholePlaneGeometry.annulus_mem_interior_core hh ?_ ?_),?_⟩
      · rw [hcn]
        have hH:1<(h:ℝ)+1:=by exact_mod_cast (show 1<h+1 by omega)
        have hi:=inv_lt_one_of_one_lt₀ hH
        nlinarith
      · rw [hcn]
        have hhR:(1:ℝ)≤h:=by exact_mod_cast hh
        nlinarith
      · change 1<‖c‖
        rw [hcn]
        norm_num
    refine BarrierClopenPieces.exterior_partition
      (fun w hw=>⟨RootSymmetry.core_neg_mem hw.1,by simpa using hw.2⟩)
      hu (hf.mono_right (fun _ hw=>hw.1)) hur
      ⟨hz,(hur hzu).trans_le (Complex.re_le_norm z)⟩ hzu hc ?_ ?_
    · intro H
      have H':=hur H
      change 1<c.re at H'
      rw [hcr] at H'
      linarith
    · intro H
      have H':=hur H
      change 1< -c.re at H'
      rw [hcr] at H'
      linarith
  · exact BarrierClopenPieces.global_partition
      (Classification.zero_not_mem_core (by positivity))
      (GeometricInputs.unit_circle_subset_coreClosure (by exact_mod_cast hh) (by simp))
      (fun _ hw=>RootSymmetry.core_neg_mem hw)
      (fun w hw=>(coreClosure_inv_iff (h:ℤ) w).mpr hw) hu hf hur hz hzu

theorem realize_family {h:ℕ} (hh:1≤h) {E G:ℕ} {extra:ℂ→Prop}
    (H:HasBarrierFamily (h:ℤ) E G extra) : HasRealizedFamily (h:ℤ) E G extra := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩:=H
  refine ⟨u,outer,whole,⟨hu,hf,hr,hw,hE,hG,hdE,hdG,heE,heG,hc⟩,?_⟩
  obtain ⟨z,hz,hzu⟩:=hw
  exact partitions hh hu hf hr hz hzu

end ArithmeticTopology.RealizedBarrierFamilies
#print axioms ArithmeticTopology.RealizedBarrierFamilies.realize_family
