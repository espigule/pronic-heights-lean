import ArithmeticTopology.BarrierFamilies
import ArithmeticTopology.StraightParabolicArcs
noncomputable section
namespace ArithmeticTopology.ShapeBarrierFamilies
open Set AlgebraicArcs StraightParabolicArcs
open BarrierFamilies (Covered)

def HasBarrierFamily (h:ℤ) (E G:ℕ) (extra:ℂ→Prop) : Prop :=
  ∃u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
    u⊆{z:ℂ | 1<z.re} ∧ (∃z∈coreClosure h,z∈u) ∧
    ∃outer whole : List AlgebraicArcs.Arc, outer.length≤E ∧ whole.length≤G ∧
      (∀a∈outer,HasDegree a 2 ∧ HasShape a) ∧ (∀a∈whole,HasDegree a 4) ∧
      (∀a∈outer,∀z∈trace a,z∉coreClosure h ∧ extra z) ∧
      (∀a∈whole,∀z∈trace a,z∉coreClosure h ∧ extra z) ∧
      (∀z∈frontier u,Covered outer z ∧ Covered outer (-z) ∧
        Covered whole z ∧ Covered whole (-z) ∧ Covered whole z⁻¹ ∧ Covered whole (-(z⁻¹)))

theorem family_mono_counts {h:ℤ} {E G E' G':ℕ} {extra:ℂ→Prop}
    (he:E≤E') (hg:G≤G') (hf:HasBarrierFamily h E G extra) : HasBarrierFamily h E' G' extra := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩ := hf
  exact ⟨u,hu,hf,hr,hw,outer,whole,hE.trans he,hG.trans hg,hdE,hdG,heE,heG,hc⟩

theorem forget {h:ℤ} {E G:ℕ} {extra:ℂ→Prop} (hf:HasBarrierFamily h E G extra) :
    BarrierFamilies.HasBarrierFamily h E G extra := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩:=hf
  exact ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,fun a ha=>(hdE a ha).1,hdG,heE,heG,hc⟩
end ArithmeticTopology.ShapeBarrierFamilies
