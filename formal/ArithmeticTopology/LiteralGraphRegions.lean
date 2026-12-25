import ArithmeticTopology.CoveredGraphSeparator

noncomputable section
namespace ArithmeticTopology.LiteralGraphRegions
open Set GraphSeparatorGeometry BoundedEscapeChecker CoveredGraphSeparator

theorem region_facts_of_graphs {h : ℤ} {arcs : List Arc}
    (hexcluded : ∀arc∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,
      z.re=arcX arc t → z.im^2=arcT arc t → z∉coreClosure h)
    {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R) {H : ℝ}
    (hH : 0<H) (hwidth : L H<R H)
    (hleft : ∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=L (t*H) → z.im^2=t*H → TraceCovered arcs z)
    (htop : ∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=(1-t)*L H+t*R H → z.im^2=H → TraceCovered arcs z)
    (hright : ∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=R (t*H) → z.im^2=t*H → TraceCovered arcs z)
    {x y : ℂ} (hx : x∈coreClosure h) (hxU : x∈region L R H)
    (_hy : y∈coreClosure h) (_hyU : y∉region L R H)
    (_hL1 : ∀t∈Icc (0:ℝ) H,1<L t) : Disjoint (frontier (region L R H)) (coreClosure h) ∧
      ∃z∈coreClosure h,z∈region L R H := by
  have hf : ∀z∈frontier (region L R H),TraceCovered arcs z := by
    intro z hz
    obtain ⟨t,ht,hl|hu|hr⟩ := frontier_three_graphs hL hR hH hwidth hz
    · exact hleft t ht z hl.1 hl.2
    · exact htop t ht z hu.1 hu.2
    · exact hright t ht z hr.1 hr.2
  refine ⟨?_,x,hx,hxU⟩
  · apply Set.disjoint_left.mpr
    intro z hz hc
    obtain ⟨arc,ha,t,ht,hx,hT⟩ := hf z hz
    exact hexcluded arc ha t ht z hx hT hc

end ArithmeticTopology.LiteralGraphRegions

#print axioms ArithmeticTopology.LiteralGraphRegions.region_facts_of_graphs
