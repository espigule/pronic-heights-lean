import ArithmeticTopology.BarrierFamilies
import ArithmeticTopology.UniformEscapeDepths
import ArithmeticTopology.BoundedResidueGuards
import ArithmeticTopology.BoundedUniformGlobalOptimized
import ArithmeticTopology.UniformBoundedGeometry
import ArithmeticTopology.UniformBoundedWitnessFamily
import ArithmeticTopology.FiniteUniformWitnessGeometry
import ArithmeticTopology.FiniteBoundedSeparators

noncomputable section
open Set
namespace ArithmeticTopology.BoundedArcDepths
open BarrierFamilies UniformEscapeDepths.Bounded
open BoundedUniformPrefix BoundedUniformModel BoundedUniformGuards BoundedResidueGuards

/-- The four global guards hold on the entire coarse chart rectangle. -/
theorem base_guards {q : ℕ} (hq : 24≤q) {v w : ℝ}
    (hv0 : -13/16≤v) (hv1 : v≤17/16) (hw0 : 0≤w) (hw1 : w≤1) :
    0<first_lower q v w ∧ 0<reject_first_larger q v w ∧
    0<second_lower q v w ∧ 0<reject_second_larger q v w := by
  have hqr : (24:ℝ)≤q := by exact_mod_cast hq
  have hu0 : 0≤(16*v+13)/30 := by linarith
  have hu1 : (16*v+13)/30≤1 := by linarith
  have hv : -13/16+30/16*((16*v+13)/30)=v := by ring
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [hv] using global_first_lower hqr hw0 hw1 hu0 hu1
  · simpa only [hv] using global_reject_first_larger hqr hw0 hw1 hu0 hu1
  · simpa only [hv] using global_second_lower hqr hw0 hw1 hu0 hu1
  · simpa only [hv] using global_reject_second_larger hqr hw0 hw1 hu0 hu1

/-- Actual closed-core exclusion on the complete left arc, for every q≥22. -/
theorem left_depth {q : ℕ} (hq : 22≤q) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) {c : ℂ}
    (hx : c.re=X q (w-residue q+1/16) (w)) (hT : c.im^2=(w)/q) :
    CertifiedDepth (q^2) 6 c := by
  have hqr : (22:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hC0,hC1⟩ := residue_bounds (q:ℤ)
  have hva : -13/16≤(w-residue q+1/16) := by linarith
  have hvb : (w-residue q+1/16)≤17/16 := by linarith
  have hwa : 0≤(w) := by linarith
  have hwb : (w)≤1 := by linarith
  have hc : 1<c.re := by rw [hx]; exact UniformBoundedGeometry.X_gt_one hqr hva hvb hwa
  have hR : c.re^2+c.im^2=R q (w-residue q+1/16) (w) := by rw [hx,hT]; rfl
  by_cases hq24 : 24≤q
  · obtain ⟨h1,h2,h3,h4⟩ := base_guards hq24 hva hvb hwa hwb
    obtain ⟨h5,h6⟩ := left_guards hq24 hw0 hw1
    exact certified_of_escape (by norm_num) hc (left_top_escape (by omega) hc hx hR h1 h2 h3 h4 h5 h6)
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := fixed_left_guards hq (show q≤23 by omega) hw0 hw1
    exact certified_of_escape (by norm_num) hc (left_top_escape (by omega) hc hx hR h1 h2 h3 h4 h5 h6)

/-- Actual closed-core exclusion on the complete top arc, for every q≥22. -/
theorem top_depth {q : ℕ} (hq : 22≤q) {v : ℝ} (hv0 : 3/16≤v) (hv1 : v≤17/16) {c : ℂ}
    (hx : c.re=X q (v) (residue q+1/8)) (hT : c.im^2=(residue q+1/8)/q) :
    CertifiedDepth (q^2) 6 c := by
  have hqr : (22:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hC0,hC1⟩ := residue_bounds (q:ℤ)
  have hva : -13/16≤(v) := by linarith
  have hvb : (v)≤17/16 := by linarith
  have hwa : 0≤(residue q+1/8) := by linarith
  have hwb : (residue q+1/8)≤1 := by linarith
  have hc : 1<c.re := by rw [hx]; exact UniformBoundedGeometry.X_gt_one hqr hva hvb hwa
  have hR : c.re^2+c.im^2=R q (v) (residue q+1/8) := by rw [hx,hT]; rfl
  by_cases hq24 : 24≤q
  · obtain ⟨h1,h2,h3,h4⟩ := base_guards hq24 hva hvb hwa hwb
    obtain ⟨h5,h6⟩ := top_guards hq24 hv0 hv1
    exact certified_of_escape (by norm_num) hc (left_top_escape (by omega) hc hx hR h1 h2 h3 h4 h5 h6)
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := fixed_top_guards hq (show q≤23 by omega) hv0 hv1
    exact certified_of_escape (by norm_num) hc (left_top_escape (by omega) hc hx hR h1 h2 h3 h4 h5 h6)

/-- Actual closed-core exclusion on the complete right arc, for every q≥22. -/
theorem right_depth {q : ℕ} (hq : 22≤q) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) {c : ℂ}
    (hx : c.re=X q (17/16) (w)) (hT : c.im^2=(w)/q) :
    CertifiedDepth (q^2) 6 c := by
  have hqr : (22:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hC0,hC1⟩ := residue_bounds (q:ℤ)
  have hva : (-13/16:ℝ)≤(17/16) := by norm_num
  have hvb : (17/16:ℝ)≤17/16 := by norm_num
  have hwa : 0≤(w) := by linarith
  have hwb : (w)≤1 := by linarith
  have hc : 1<c.re := by rw [hx]; exact UniformBoundedGeometry.X_gt_one hqr hva hvb hwa
  have hR : c.re^2+c.im^2=R q (17/16) (w) := by rw [hx,hT]; rfl
  by_cases hq24 : 24≤q
  · obtain ⟨h1,h2,h3,h4⟩ := base_guards hq24 hva hvb hwa hwb
    have h5 := right_guards hq24 hw0 hw1
    exact certified_of_escape (by norm_num) hc (right_escape (by omega) hc hx hR h1 h2 h3 h4 h5)
  · obtain ⟨h1,h2,h3,h4,h5⟩ := fixed_right_guards hq (show q≤23 by omega) hw0 hw1
    exact certified_of_escape (by norm_num) hc (right_escape (by omega) hc hx hR h1 h2 h3 h4 h5)


end ArithmeticTopology.BoundedArcDepths
