import ArithmeticTopology.BoundedResidueGuards
import ArithmeticTopology.BoundedUniformGlobalOptimized
import ArithmeticTopology.UniformBoundedGeometry
import ArithmeticTopology.UniformBoundedWitnessFamily
import ArithmeticTopology.FiniteUniformWitnessGeometry
import ArithmeticTopology.FiniteBoundedSeparators

noncomputable section
open Set
namespace ArithmeticTopology.UniformBoundedSeparators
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
theorem left_excluded {q : ℕ} (hq : 22≤q) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) {c : ℂ}
    (hx : c.re=X q (w-residue q+1/16) (w)) (hT : c.im^2=(w)/q) :
    c∉coreClosure ((q:ℤ)^2) := by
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
    exact left_top_not_mem_core (by omega) hc hx hR h1 h2 h3 h4 h5 h6
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := fixed_left_guards hq (show q≤23 by omega) hw0 hw1
    exact left_top_not_mem_core (by omega) hc hx hR h1 h2 h3 h4 h5 h6

/-- Actual closed-core exclusion on the complete top arc, for every q≥22. -/
theorem top_excluded {q : ℕ} (hq : 22≤q) {v : ℝ} (hv0 : 3/16≤v) (hv1 : v≤17/16) {c : ℂ}
    (hx : c.re=X q (v) (residue q+1/8)) (hT : c.im^2=(residue q+1/8)/q) :
    c∉coreClosure ((q:ℤ)^2) := by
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
    exact left_top_not_mem_core (by omega) hc hx hR h1 h2 h3 h4 h5 h6
  · obtain ⟨h1,h2,h3,h4,h5,h6⟩ := fixed_top_guards hq (show q≤23 by omega) hv0 hv1
    exact left_top_not_mem_core (by omega) hc hx hR h1 h2 h3 h4 h5 h6

/-- Actual closed-core exclusion on the complete right arc, for every q≥22. -/
theorem right_excluded {q : ℕ} (hq : 22≤q) {w : ℝ} (hw0 : 0≤w) (hw1 : w≤residue q+1/8) {c : ℂ}
    (hx : c.re=X q (17/16) (w)) (hT : c.im^2=(w)/q) :
    c∉coreClosure ((q:ℤ)^2) := by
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
    exact right_not_mem_core (by omega) hc hx hR h1 h2 h3 h4 h5
  · obtain ⟨h1,h2,h3,h4,h5⟩ := fixed_right_guards hq (show q≤23 by omega) hw0 hw1
    exact right_not_mem_core (by omega) hc hx hR h1 h2 h3 h4 h5

/-- Every height in the residual bounded block q²−2,...,q² has an actual
separator, with every arithmetic, geometric and witness input discharged. -/
theorem bounded_nat {q : ℕ} (hq : 22≤q) {h : ℤ}
    (hl : (q:ℤ)^2-2≤h) (hu : h≤(q:ℤ)^2) : Classification.HasCoreSeparator h := by
  have hqz : (22:ℤ)≤q := by exact_mod_cast hq
  have hh : 1≤h := by nlinarith [sq_nonneg ((q:ℤ)-22)]
  have hqr : (22:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hC0,hC1⟩ := residue_bounds (q:ℤ)
  have hwitness : ∃ v : ℝ, (X q v 0:ℂ)∈coreClosure h ∧
      -residue q+1/16<v ∧ v<17/16 := by
    by_cases hq40 : 40≤q
    · obtain ⟨v,hv,ha,hb⟩ := UniformBoundedWitnessFamily.large_witness hq40
      exact ⟨v,coreClosure_mono (by omega) (interior_subset hv),ha,hb⟩
    · obtain ⟨v,hv,ha,hb⟩ := FiniteUniformWitnessGeometry.finite_witness hqz
        (show (q:ℤ)≤39 by exact_mod_cast (show q≤39 by omega)) (residue_floor (q:ℤ))
      exact ⟨v,coreClosure_mono hl (interior_subset hv),ha,hb⟩
  obtain ⟨v,hv,ha,hb⟩ := hwitness
  apply UniformBoundedGeometry.separator_of_arcs hh hqr hC0 hC1
    (v := v) ?_ ?_ ?_ ha hb hv
  · intro w hw c hx hT hc
    exact left_excluded hq hw.1 hw.2 hx hT (coreClosure_mono hu hc)
  · intro v hv c hx hT hc
    exact top_excluded hq hv.1 hv.2 hx hT (coreClosure_mono hu hc)
  · intro w hw c hx hT hc
    exact right_excluded hq hw.1 hw.2 hx hT (coreClosure_mono hu hc)

theorem bounded_large (h q : ℤ) (hq : 22≤q) (hl : q^2-2≤h) (hu : h≤q^2) :
    Classification.HasCoreSeparator h := by
  have hc : (q.toNat:ℤ)=q := Int.toNat_of_nonneg (by omega)
  have hqn : 22≤q.toNat := by omega
  apply bounded_nat hqn
  · simpa only [hc] using hl
  · simpa only [hc] using hu

/-- The complete bounded field of the main classification's separator input. -/
theorem bounded_family (h q : ℤ) (hq : 5≤q) (hl : q^2-2≤h) (hu : h≤q^2) :
    Classification.HasCoreSeparator h := by
  by_cases hq22 : 22≤q
  · exact bounded_large h q hq22 hl hu
  · exact FiniteBoundedSeparators.bounded_family_five_to_twenty_one h q hq (by omega) hl hu

end ArithmeticTopology.UniformBoundedSeparators
