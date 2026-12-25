import ArithmeticTopology.GraphRightGeometry
import ArithmeticTopology.FiniteArcInventory

noncomputable section
namespace ArithmeticTopology.CoveredGraphSeparator
open Set GraphSeparatorGeometry BoundedEscapeChecker

def TraceCovered (arcs : List Arc) (z : ℂ) : Prop :=
  ∃arc∈arcs,∃t∈Icc (0:ℝ) 1,z.re=arcX arc t ∧ z.im^2=arcT arc t

def HasCoveredRightSeparator (h : ℤ) (arcs : List Arc) : Prop :=
  ∃u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
    u ⊆ {z:ℂ | 1<z.re} ∧ (∃z∈coreClosure h,z∈u) ∧
      ∀z∈frontier u,TraceCovered arcs z

theorem covered_right_separator_of_graphs {h : ℤ} {arcs : List Arc}
    (hexcluded : ∀arc∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,
      z.re=arcX arc t → z.im^2=arcT arc t → z∉coreClosure h)
    {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R) {H : ℝ}
    (hH : 0<H) (hwidth : L H<R H)
    (hleft : ∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=L (t*H) → z.im^2=t*H → TraceCovered arcs z)
    (htop : ∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=(1-t)*L H+t*R H → z.im^2=H → TraceCovered arcs z)
    (hright : ∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=R (t*H) → z.im^2=t*H → TraceCovered arcs z)
    {x y : ℂ} (hx : x∈coreClosure h) (hxU : x∈region L R H)
    (_hy : y∈coreClosure h) (_hyU : y∉region L R H)
    (hL1 : ∀t∈Icc (0:ℝ) H,1<L t) : HasCoveredRightSeparator h arcs := by
  have hf : ∀z∈frontier (region L R H),TraceCovered arcs z := by
    intro z hz
    obtain ⟨t,ht,hl|hu|hr⟩ := frontier_three_graphs hL hR hH hwidth hz
    · exact hleft t ht z hl.1 hl.2
    · exact htop t ht z hu.1 hu.2
    · exact hright t ht z hr.1 hr.2
  refine ⟨region L R H,region_isOpen hL hR H,?_,?_,⟨x,hx,hxU⟩,hf⟩
  · apply Set.disjoint_left.mpr
    intro z hz hc
    obtain ⟨arc,ha,t,ht,hx,hT⟩ := hf z hz
    exact hexcluded arc ha t ht z hx hT hc
  · intro z hz
    exact (hL1 (z.im^2) ⟨sq_nonneg _,hz.1.le⟩).trans hz.2.1

end ArithmeticTopology.CoveredGraphSeparator
