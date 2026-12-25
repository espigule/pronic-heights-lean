import ArithmeticTopology.RightCoreSeparator
import ArithmeticTopology.GraphSeparatorGeometry
noncomputable section
open Set
namespace ArithmeticTopology.GraphRightGeometry
open GraphSeparatorGeometry

theorem right_separator_of_graphs {h : ℤ} {L R : ℝ → ℝ}
    (hL : Continuous L) (hR : Continuous R) {H : ℝ}
    (hH : 0 < H) (hwidth : L H < R H)
    (hleft : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=L (t*H) → z.im^2=t*H → z ∉ coreClosure h)
    (htop : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=(1-t)*L H+t*R H → z.im^2=H → z ∉ coreClosure h)
    (hright : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=R (t*H) → z.im^2=t*H → z ∉ coreClosure h)
    {x y : ℂ} (hx : x ∈ coreClosure h) (hxU : x ∈ region L R H)
    (_hy : y ∈ coreClosure h) (_hyU : y ∉ region L R H)
    (hL1 : ∀ t ∈ Icc (0 : ℝ) H, 1 < L t) :
    RightCoreSeparator.HasRightSeparator h := by
  refine ⟨region L R H,region_isOpen hL hR H,?_,?_,x,hx,hxU⟩
  · apply Set.disjoint_left.mpr
    intro z hz
    obtain ⟨t,ht,hcases⟩ := frontier_three_graphs hL hR hH hwidth hz
    rcases hcases with hl|htp|hr
    · exact hleft t ht z hl.1 hl.2
    · exact htop t ht z htp.1 htp.2
    · exact hright t ht z hr.1 hr.2
  · intro z hz
    exact (hL1 (z.im^2) ⟨sq_nonneg _,hz.1.le⟩).trans hz.2.1

end ArithmeticTopology.GraphRightGeometry
#print axioms ArithmeticTopology.GraphRightGeometry.right_separator_of_graphs
