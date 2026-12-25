import ArithmeticTopology.UniformVerticalSeparator
import ArithmeticTopology.UpperVerticalSeparator

/-! Two concrete small-height instances of the proved vertical barriers. -/
noncomputable section
open Set
open scoped Topology
namespace ArithmeticTopology.SmallVerticalSeparators
open UniformVerticalSeparator CorePrefixExclusion

private theorem separator_of_line {h : ℤ} (hh : 1 ≤ h) {x : ℝ} (hx : 1 < x)
    (hexclude : ∀ c : ℂ, c.re = x → c ∉ coreClosure h)
    {w : ℂ} (hw : w ∈ coreClosure h) (hwx : x < w.re) :
    Classification.HasCoreSeparator h := by
  let U : Set ℂ := {c | x < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : Disjoint (frontier U) (coreClosure h) := by
    apply Set.disjoint_left.mpr
    intro c hc
    have he := frontier_lt_subset_eq continuous_const Complex.continuous_re hc
    exact hexclude c he.symm
  refine ⟨U,hU,hf,w,1,hw,hwx,?_,?_⟩
  · exact GeometricInputs.unit_circle_subset_coreClosure hh (by simp)
  · change ¬ x < (1:ℂ).re
    simpa only [Complex.one_re] using not_lt_of_ge hx.le

/-- The rational line Re(c)=71/17 separates the actual height-thirteen core. -/
theorem height_thirteen_separator : Classification.HasCoreSeparator 13 := by
  apply separator_of_line (by norm_num : (1:ℤ)≤13)
    (cut_gt_one (by norm_num : (3:ℝ)≤4))
  · intro c hc
    exact cut_not_mem_core (by decide : 1≤13) (q := 4)
      (by norm_num) (by norm_num) hc
  · exact eta_mem_core (h := 13) (q := 4) (by norm_num) (by norm_num)
  · exact cut_lt_add_half (by norm_num : (3:ℝ)≤4)

/-- The rational line Re(c)=793/170 separates the actual height-seventeen
core; its outer witness is the explicit nonreal parameter 5+i. -/
theorem height_seventeen_separator : Classification.HasCoreSeparator 17 := by
  have ha : (3:ℝ) ≤ 9/2 := by norm_num
  apply separator_of_line (by norm_num : (1:ℤ)≤17) (cut_gt_one ha)
  · intro c hc
    obtain ⟨hA,hB⟩ := cut_margins ha (by norm_num : (17:ℝ)≤(9/2)^2-3)
    apply escapes_not_mem_core (by decide : 1≤17) (hc ▸ cut_gt_one ha)
    apply vertical_escape_of_margins (k := 8) (cut_gt_one ha) _ _ hc
    · norm_num at hA ⊢
      exact hA
    · norm_num at hB ⊢
      exact hB
  · exact UpperVerticalSeparator.witness_mem_core (h := 17) (q := 4)
      (by norm_num) (by norm_num)
  · have he := cut_lt_add_half ha
    norm_num [UpperVerticalSeparator.witness] at he ⊢
    exact he

end ArithmeticTopology.SmallVerticalSeparators
#print axioms ArithmeticTopology.SmallVerticalSeparators.height_thirteen_separator
#print axioms ArithmeticTopology.SmallVerticalSeparators.height_seventeen_separator
