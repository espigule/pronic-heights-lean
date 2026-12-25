import ArithmeticTopology.SupportFace
import Mathlib.Analysis.Convex.Hull

/-! The actual support gap prevents any hull with the usual containment and
frontier properties from being convex. No carrier-existence result is assumed
or asserted here. -/
noncomputable section
open Set Metric
open scoped Topology
namespace ArithmeticTopology.SupportHull
open ActualAttractor SupportFace

private theorem support_mem_frontier {F : Set ℂ} {p : ℂ}
    (hp : p ∈ F) (hupper : ∀ y ∈ F, y.im ≤ p.im) : p ∈ frontier F := by
  refine ⟨subset_closure hp, ?_⟩
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  let q : ℂ := p + (ε/2 : ℝ) * Complex.I
  have hq : q ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    dsimp [q]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε), Complex.norm_I, mul_one]
    linarith
  have hle := hupper q (interior_subset (hball hq))
  dsimp [q] at hle
  norm_num at hle
  linarith

private theorem upper_convexHull {E : Set ℂ} {x : ℂ}
    (hupper : ∀ y ∈ E, y.im ≤ x.im) :
    ∀ y ∈ convexHull ℝ E, y.im ≤ x.im := by
  exact convexHull_min hupper (convex_halfSpace_le Complex.imLm.isLinear x.im)

private theorem translated_mem_of_convex {F : Set ℂ} {x : ℂ} {t : ℝ}
    (hF : Convex ℝ F) (hx : x ∈ F) (hx2 : x+2 ∈ F)
    (ht0 : 0 ≤ t) (ht2 : t ≤ 2) : x+(t : ℂ) ∈ F := by
  have h := hF hx hx2 (a := 1-t/2) (b := t/2) (by linarith) (by positivity)
    (by ring)
  convert h using 1
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

/-- A support segment of the actual convex hull contains a boundary point
missing from the actual attractor whenever the nonreal parameter lies below
the area threshold. -/
theorem actual_convexHull_frontier_gap {h : ℕ} (hh : 1 ≤ h) {z : ℂ}
    (hz : ‖z‖ < 1) (him : z.im ≠ 0)
    (hsmall : ((h : ℝ)+1)*‖z‖^2 < 1) :
    ∃ p : ℂ, p ∈ frontier (convexHull ℝ (attractor h z)) ∧ p ∉ attractor h z := by
  obtain ⟨x,hx,hx2,hupper,t,ht0,ht2,hgap⟩ := actual_upper_support_gap hh hz him hsmall
  have hp := translated_mem_of_convex (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hx2) ht0.le ht2.le
  refine ⟨x+(t : ℂ), support_mem_frontier hp ?_, hgap⟩
  intro y hy
  simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using upper_convexHull hupper y hy

/-- Any hull of the actual attractor that lies in its convex hull and has its
frontier in the attractor is nonconvex in the nonreal, subcritical regime.
These explicit containment and boundary hypotheses are the usual filled-hull
properties; this theorem does not define or construct a filled hull. -/
theorem not_convex_of_hull_properties {h : ℕ} (hh : 1 ≤ h) {z : ℂ}
    (hz : ‖z‖ < 1) (him : z.im ≠ 0)
    (hsmall : ((h : ℝ)+1)*‖z‖^2 < 1) {F : Set ℂ}
    (hEF : attractor h z ⊆ F) (hFH : F ⊆ convexHull ℝ (attractor h z))
    (hfront : frontier F ⊆ attractor h z) : ¬ Convex ℝ F := by
  intro hF
  obtain ⟨x,hx,hx2,hupper,t,ht0,ht2,hgap⟩ := actual_upper_support_gap hh hz him hsmall
  have hp := translated_mem_of_convex hF (hEF hx) (hEF hx2) ht0.le ht2.le
  apply hgap (hfront (support_mem_frontier hp ?_))
  intro y hy
  simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using
    upper_convexHull hupper y (hFH hy)

end ArithmeticTopology.SupportHull
#print axioms ArithmeticTopology.SupportHull.actual_convexHull_frontier_gap
#print axioms ArithmeticTopology.SupportHull.not_convex_of_hull_properties
