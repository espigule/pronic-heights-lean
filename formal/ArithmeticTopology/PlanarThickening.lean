import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Path connections in open metric neighborhoods of connected plane sets. -/
noncomputable section
open Set Metric
open scoped Pointwise
namespace ArithmeticTopology.PlanarThickening

/-- Every positive open metric thickening of a connected plane set is path
connected. No compactness or path connectedness of the original set is used. -/
theorem isPathConnected_thickening {K : Set (ℝ × ℝ)} (hK : IsConnected K)
    {ε : ℝ} (hε : 0 < ε) : IsPathConnected (Metric.thickening ε K) := by
  have hball : IsConnected (Metric.ball (0 : ℝ × ℝ) ε) :=
    (convex_ball 0 ε).isConnected ⟨0, by simpa using hε⟩
  have himage := (hK.prod hball).image (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1+p.2)
    (continuous_fst.add continuous_snd).continuousOn
  rw [Set.add_image_prod, add_ball_zero] at himage
  exact Metric.isOpen_thickening.isConnected_iff_isPathConnected.mp himage

/-- Any two actual points of a connected plane set can be joined inside each
positive open thickening of that set. -/
theorem joinedIn_thickening {K : Set (ℝ × ℝ)} (hK : IsConnected K)
    {ε : ℝ} (hε : 0 < ε) {x y : ℝ × ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    JoinedIn (Metric.thickening ε K) x y :=
  (isPathConnected_thickening hK hε).joinedIn x
    (Metric.self_subset_thickening hε K hx) y (Metric.self_subset_thickening hε K hy)

end ArithmeticTopology.PlanarThickening

#print axioms ArithmeticTopology.PlanarThickening.isPathConnected_thickening
#print axioms ArithmeticTopology.PlanarThickening.joinedIn_thickening
