import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Complex
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Set MeasureTheory Metric
open scoped ENNReal
namespace ArithmeticTopology.AreaObstruction

/-- Complex multiplication scales planar area by the squared modulus. -/
theorem volume_mul_image (z : ℂ) (K : Set ℂ) :
    volume ((fun w : ℂ => z*w) '' K) = ENNReal.ofReal (‖z‖^2) * volume K := by
  have h := Measure.addHaar_image_linearMap (volume : Measure ℂ) (Algebra.lmul ℝ ℂ z) K
  rw [← Algebra.norm_apply, Algebra.norm_complex_apply,
    Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg ‖z‖)] at h
  exact h

/-- Translation does not change the similarity area factor. -/
theorem volume_affine_image (a z : ℂ) (K : Set ℂ) :
    volume ((fun w : ℂ => a+z*w) '' K) = ENNReal.ofReal (‖z‖^2) * volume K := by
  have him : (fun w : ℂ => a+z*w) '' K =
      (fun w : ℂ => -a+w) ⁻¹' ((fun w : ℂ => z*w) '' K) := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨v,hv,by ring⟩
    · rintro ⟨v,hv,he⟩
      refine ⟨v,hv,?_⟩
      change z*v = -a+w at he
      linear_combination he
  rw [him, measure_preimage_add, volume_mul_image]

/-- A finite family of nested similarity images cannot be disjoint if their
combined area multiplier exceeds one. This is the exact area obstruction. -/
theorem exists_overlap_of_area_expansion {n : ℕ} (a : Fin n → ℂ) (z : ℂ)
    {K : Set ℂ} (hK : IsCompact K) (hpos : 0 < volume K)
    (hsub : (⋃ i, (fun w : ℂ => a i + z*w) '' K) ⊆ K)
    (hexp : 1 < (n : ℝ)*‖z‖^2) :
    ∃ i j : Fin n, i ≠ j ∧
      (((fun w : ℂ => a i+z*w) '' K) ∩ ((fun w : ℂ => a j+z*w) '' K)).Nonempty := by
  classical
  by_contra hnone
  have hd : Pairwise (fun i j : Fin n =>
      Disjoint ((fun w : ℂ => a i+z*w) '' K) ((fun w : ℂ => a j+z*w) '' K)) := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun w hi hj => hnone ⟨i,j,hij,w,hi,hj⟩)
  have hm (i : Fin n) : MeasurableSet ((fun w : ℂ => a i+z*w) '' K) :=
    (hK.image (by fun_prop)).measurableSet
  have he := measure_iUnion (μ := (volume : Measure ℂ)) hd hm
  simp_rw [volume_affine_image] at he
  have hle : volume (⋃ i, (fun w : ℂ => a i+z*w) '' K) ≤ volume K := measure_mono hsub
  rw [he] at hle
  have htop : volume K ≠ ∞ := hK.measure_lt_top.ne
  have hreal := ENNReal.toReal_mono htop hle
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sq_nonneg ‖z‖)] at hreal
  have hp : 0 < (volume K).toReal := ENNReal.toReal_pos hpos.ne' htop
  nlinarith [mul_pos (sub_pos.mpr hexp) hp]

/-- Connected compact approximations at arbitrarily small distance force
connectedness of the original compact set. -/
theorem connected_of_arbitrarily_close_connected_supersets {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ C : Set ℂ,
      IsConnected C ∧ K ⊆ C ∧ C ⊆ cthickening ε K) : IsConnected K := by
  refine ⟨hne, ?_⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK.isClosed]
  intro A B hA hB hcover hdisj
  obtain ⟨U,V,hU,hV,hAU,hBV,hUV⟩ := normal_separation hA hB hdisj
  have hKU : K ⊆ U ∪ V := hcover.trans (union_subset_union hAU hBV)
  obtain ⟨ε,hε,hsmall⟩ := hK.exists_cthickening_subset_open (hU.union hV) hKU
  obtain ⟨C,hC,hKC,hclose⟩ := happrox ε hε
  by_cases hKA : K ⊆ A
  · exact Or.inl hKA
  · right
    intro x hx
    by_contra hxB
    obtain ⟨y,hy,hyA⟩ := not_subset.mp hKA
    have hxA : x ∈ A := (hcover hx).resolve_right hxB
    have hyB : y ∈ B := (hcover hy).resolve_left hyA
    obtain ⟨w,_,hwU,hwV⟩ := hC.isPreconnected U V hU hV (hclose.trans hsmall)
      ⟨x,hKC hx,hAU hxA⟩ ⟨y,hKC hy,hBV hyB⟩
    exact Set.disjoint_left.mp hUV hwU hwV

end ArithmeticTopology.AreaObstruction

#print axioms ArithmeticTopology.AreaObstruction.volume_mul_image
#print axioms ArithmeticTopology.AreaObstruction.volume_affine_image
#print axioms ArithmeticTopology.AreaObstruction.exists_overlap_of_area_expansion
#print axioms ArithmeticTopology.AreaObstruction.connected_of_arbitrarily_close_connected_supersets
