import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Data.Real.Basic

/-! Coordinate clipping preserves arbitrarily small neighborhoods of a set
contained in a rectangle. The product metric is the standard sup metric. -/

noncomputable section
open Set Metric
namespace ArithmeticTopology.PlanarNeighborhoods

abbrev Plane := ℝ × ℝ

def rectangleClamp (a b c d : ℝ) (z : Plane) : Plane :=
  (max a (min b z.1), max c (min d z.2))

theorem lipschitz_rectangleClamp (a b c d : ℝ) :
    LipschitzWith 1 (rectangleClamp a b c d) := by
  simpa [rectangleClamp] using
    ((LipschitzWith.prod_fst.const_min b).const_max a).prodMk
      ((LipschitzWith.prod_snd.const_min d).const_max c)

theorem rectangleClamp_mem {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (z : Plane) :
    rectangleClamp a b c d z ∈ Set.Icc (a,c) (b,d) := by
  exact ⟨⟨le_max_left _ _, le_max_left _ _⟩,
    ⟨max_le hab (min_le_left _ _), max_le hcd (min_le_left _ _)⟩⟩

theorem rectangleClamp_eq_of_mem {a b c d : ℝ} {z : Plane}
    (hz : z ∈ Set.Icc (a,c) (b,d)) : rectangleClamp a b c d z = z := by
  ext
  · simp only [rectangleClamp, min_eq_right hz.2.1, max_eq_right hz.1.1]
  · simp only [rectangleClamp, min_eq_right hz.2.2, max_eq_right hz.1.2]

theorem rectangleClamp_mem_thickening {K : Set Plane} {a b c d ε : ℝ}
    (hK : K ⊆ Set.Icc (a,c) (b,d)) {z : Plane} (hz : z ∈ thickening ε K) :
    rectangleClamp a b c d z ∈ thickening ε K := by
  obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.mp hz
  refine mem_thickening_iff.mpr ⟨w, hw, ?_⟩
  have hdist := (lipschitz_rectangleClamp a b c d).dist_le_mul z w
  rw [rectangleClamp_eq_of_mem (hK hw)] at hdist
  simp only [NNReal.coe_one, one_mul] at hdist
  exact hdist.trans_lt hzw

end ArithmeticTopology.PlanarNeighborhoods

#print axioms ArithmeticTopology.PlanarNeighborhoods.rectangleClamp_mem_thickening
