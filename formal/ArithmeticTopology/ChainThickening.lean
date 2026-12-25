import ArithmeticTopology.ActualAttractor
import Mathlib.Analysis.Normed.Module.Convex

/-! The actual short-chain gap controls path connections in neighborhoods.
No connectedness of the original attractor is assumed. -/
noncomputable section
open Set Metric
open scoped Topology
namespace ArithmeticTopology.ChainThickening

private theorem pair_joinedIn_thickening {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (hxy : dist x y < 2*r) :
    JoinedIn (thickening r K) x y := by
  let m : ℂ := (x+y)/2
  have hmx : dist m x = dist x y / 2 := by
    have he : m-x = (y-x)/2 := by dsimp [m]; ring
    rw [dist_eq_norm, he, norm_div]
    norm_num
    rw [← dist_eq_norm, dist_comm]
  have hmy : dist m y = dist x y / 2 := by
    have he : m-y = (x-y)/2 := by dsimp [m]; ring
    rw [dist_eq_norm, he, norm_div]
    norm_num
    rw [← dist_eq_norm]
  have hmx' : m ∈ ball x r := by rw [mem_ball, hmx]; linarith
  have hmy' : m ∈ ball y r := by rw [mem_ball, hmy]; linarith
  have hcx := (convex_ball x r).isPathConnected ⟨x, mem_ball_self hr⟩
  have hcy := (convex_ball y r).isPathConnected ⟨y, mem_ball_self hr⟩
  exact ((hcx.joinedIn x (mem_ball_self hr) m hmx').mono (ball_subset_thickening hx r)).trans
    ((hcy.joinedIn m hmy' y (mem_ball_self hr)).mono (ball_subset_thickening hy r))

/-- A finite chain with steps less than twice the neighborhood radius gives an
actual path inside the open thickening. -/
theorem joinedIn_thickening_of_short_chain {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    {x y : K}
    (hc : Relation.ReflTransGen (fun a b : K => dist a b < 2*r) x y) :
    JoinedIn (thickening r K) x.val y.val := by
  induction hc with
  | refl => exact JoinedIn.refl (self_subset_thickening hr K x.property)
  | @tail b c hbc hstep ih =>
    exact ih.trans (pair_joinedIn_thickening hr b.property c.property hstep)

/-- For the actual compact digit attractor, every open thickening of radius
strictly greater than half the attained adjacent gap is path connected. The
attractor itself may be disconnected. -/
theorem actual_attractor_gap_thickening {h : ℕ} (hh : 1 ≤ h) {z : ℂ}
    (hz : ‖z‖ < 1) :
    ∃ δ : ℝ, 0 ≤ δ ∧
      (∃ x ∈ ActualAttractor.attractor h z, ∃ y ∈ ActualAttractor.attractor h z,
        dist (ActualAttractor.piece h z 0 x)
          (ActualAttractor.piece h z ⟨1, by omega⟩ y) = δ) ∧
      (∀ x ∈ ActualAttractor.attractor h z, ∀ y ∈ ActualAttractor.attractor h z,
        δ ≤ dist (ActualAttractor.piece h z 0 x)
          (ActualAttractor.piece h z ⟨1, by omega⟩ y)) ∧
      ∀ r : ℝ, δ < 2*r → IsPathConnected (thickening r (ActualAttractor.attractor h z)) := by
  obtain ⟨δ, hδ, hattain, hmin, hchain⟩ := ActualAttractor.actual_attractor_short_chains hh hz
  refine ⟨δ, hδ, hattain, hmin, ?_⟩
  intro r hrδ
  have hr : 0 < r := by linarith
  have hshort (x y : ActualAttractor.attractor h z) :
      Relation.ReflTransGen (fun a b : ActualAttractor.attractor h z => dist a b < 2*r) x y := by
    have he : δ + (2*r-δ) = 2*r := by ring
    simpa only [he] using hchain (2*r-δ) (by linarith) x y
  apply isPathConnected_iff.mpr
  obtain ⟨a, ha⟩ := ActualAttractor.attractor_nonempty h z
  refine ⟨⟨a, self_subset_thickening hr _ ha⟩, ?_⟩
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := mem_thickening_iff.mp hx
  obtain ⟨b, hb, hyb⟩ := mem_thickening_iff.mp hy
  have hca := (convex_ball a r).isPathConnected ⟨a, mem_ball_self hr⟩
  have hcb := (convex_ball b r).isPathConnected ⟨b, mem_ball_self hr⟩
  have hab := joinedIn_thickening_of_short_chain hr (hshort ⟨a,ha⟩ ⟨b,hb⟩)
  exact ((hca.joinedIn x hxa a (mem_ball_self hr)).mono (ball_subset_thickening ha r)).trans
    (hab.trans ((hcb.joinedIn b (mem_ball_self hr) y hyb).mono (ball_subset_thickening hb r)))

end ArithmeticTopology.ChainThickening
#print axioms ArithmeticTopology.ChainThickening.joinedIn_thickening_of_short_chain
#print axioms ArithmeticTopology.ChainThickening.actual_attractor_gap_thickening
