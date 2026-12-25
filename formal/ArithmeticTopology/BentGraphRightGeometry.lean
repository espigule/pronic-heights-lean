import ArithmeticTopology.RightCoreSeparator
import ArithmeticTopology.BentGraphSeparatorGeometry
noncomputable section
open Set
namespace ArithmeticTopology.BentGraphRightGeometry
open BentGraphSeparatorGeometry
theorem right_separator_of_three_parts {h : ℤ} {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) {T : ℝ}
    (horder : ∀ t ∈ Icc (0:ℝ) T, A t ≤ B t)
    (hlower : ∀ z : ℂ, z.im^2 ≤ T → z.re=A (z.im^2) → z ∉ coreClosure h)
    (hconnector : ∀ z : ℂ, z.im^2=T → A T ≤ z.re → z.re ≤ B T → z ∉ coreClosure h)
    (hupper : ∀ z : ℂ, T ≤ z.im^2 → z.re=B (z.im^2) → z ∉ coreClosure h)
    {x y : ℂ} (hx : x ∈ coreClosure h) (hxU : x ∈ region A B T)
    (_hy : y ∈ coreClosure h) (_hyU : y ∉ region A B T)
    (hr : region A B T ⊆ {z : ℂ | 1 < z.re}) :
    RightCoreSeparator.HasRightSeparator h := by
  refine ⟨region A B T,region_isOpen hA hB T,?_,hr,x,hx,hxU⟩
  apply Set.disjoint_left.mpr
  intro z hz
  rcases frontier_three_parts hA hB horder hz with ha|hb|hc
  · exact hlower z ha.1 ha.2
  · exact hconnector z hb.1 hb.2.1 hb.2.2
  · exact hupper z hc.1 hc.2


end ArithmeticTopology.BentGraphRightGeometry
#print axioms ArithmeticTopology.BentGraphRightGeometry.right_separator_of_three_parts
