import ArithmeticTopology.HeightSixAnalyticControl
import ArithmeticTopology.HeightSixAnalyticCover
import ArithmeticTopology.HeightSixAnalyticEntry
import ArithmeticTopology.HeightSixLowerJoin

/-! The literal compact-strip claim, including its boundary and the real axis,
for the actual height-six core. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixLiteralWidth

theorem interior_width {c : ℂ} (hl : (137:ℝ)/50 ≤ c.re)
    (hr : c.re ≤ (2999:ℝ)/1000) (hy : |c.im| ≤ (1:ℝ)/1000000) :
    c ∈ interior (coreClosure 6) :=
  HeightSixAnalyticWords.interior_of_certificates hl hr hy
    (HeightSixAnalyticCover.short_returns hl hr) (HeightSixAnalyticEntry.entry hl hr)

theorem closed_strip_subset :
    {c : ℂ | (137:ℝ)/50 ≤ c.re ∧ c.re ≤ (2999:ℝ)/1000 ∧
      |c.im| ≤ (1:ℝ)/1000000} ⊆ interior (coreClosure 6) := by
  rintro c ⟨hl,hr,hy⟩
  exact interior_width hl hr hy

theorem real_interval_interior {x : ℝ} (hx : 1<x) (hu : x≤(2999:ℝ)/1000) :
    (x:ℂ) ∈ interior (coreClosure 6) := by
  by_cases hl : (137:ℝ)/50≤x
  · exact interior_width hl hu (by simp)
  · exact HeightSixLowerJoin.one_to_join_mem_interior_core hx (le_of_not_ge hl)

end ArithmeticTopology.HeightSixLiteralWidth
#print axioms ArithmeticTopology.HeightSixLiteralWidth.interior_width
#print axioms ArithmeticTopology.HeightSixLiteralWidth.closed_strip_subset
#print axioms ArithmeticTopology.HeightSixLiteralWidth.real_interval_interior
