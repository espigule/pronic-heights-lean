import ArithmeticTopology.ActualRegularity
import ArithmeticTopology.RootSymmetry

/-! A real exterior interval determines the exact reciprocal planar-interior trace. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ArithmeticTopology.RealInteriorTraceAssembly

theorem interior_core_neg_mem {h : ℤ} {z : ℂ}
    (hz : z∈interior (coreClosure h)) : -z∈interior (coreClosure h) := by
  have heq : (fun w : ℂ => -w) ⁻¹' coreClosure h=coreClosure h := by
    ext w
    exact RootSymmetry.core_neg_iff h w
  have hc : ContinuousAt (fun w : ℂ => -w) (-z) := continuous_neg.continuousAt
  have hn : coreClosure h∈𝓝 (-(-z)) := by
    simpa only [neg_neg] using mem_interior_iff_mem_nhds.mp hz
  apply mem_interior_iff_mem_nhds.mpr
  simpa only [heq] using hc.preimage_mem_nhds hn

theorem strict_upper_bound {h : ℤ} {q x : ℝ}
    (hb : ∀y : ℝ, (y : ℂ)∈coreClosure h → |y|≤q)
    (hx : (x : ℂ)∈interior (coreClosure h)) : |x|<q := by
  let U : Set ℝ := {y | (y : ℂ)∈interior (coreClosure h)}
  have hU : IsOpen U := isOpen_interior.preimage Complex.continuous_ofReal
  have hs : U⊆Icc (-q) q := by
    intro y hy
    exact abs_le.mp (hb y (interior_subset hy))
  have hi := interior_maximal hs hU hx
  rw [interior_Icc] at hi
  exact abs_lt.mpr hi

theorem real_interior_iff {h : ℕ} (hh : 1≤h) {q : ℝ} (hq : 1<q)
    (hb : ∀y : ℝ, (y : ℂ)∈coreClosure (h : ℤ) → |y|≤q)
    (he : ∀y : ℝ, 1<y → y<q → (y : ℂ)∈interior (coreClosure (h : ℤ)))
    {x : ℝ} :
    (x : ℂ)∈interior (coreClosure (h : ℤ)) ↔ q⁻¹ < |x| ∧ |x|<q := by
  constructor
  · intro hx
    have hx0 : x≠0 := by
      intro heq
      subst x
      exact Classification.zero_not_mem_core (by positivity : (0 : ℤ)≤h) (interior_subset hx)
    have hi : ((x⁻¹ : ℝ) : ℂ)∈interior (coreClosure (h : ℤ)) := by
      simpa only [Complex.ofReal_inv] using ActualRegularity.interior_core_inv_mem hx
    have hb' : |x|⁻¹<q := by simpa only [abs_inv] using strict_upper_bound hb hi
    exact ⟨(inv_lt_comm₀ (abs_pos.mpr hx0) (by linarith : 0<q)).mp hb',
      strict_upper_bound hb hx⟩
  · rintro ⟨hl,hr⟩
    have hp : 0< |x| := lt_trans (inv_pos.mpr (by linarith : 0<q)) hl
    have ha : ((|x| : ℝ) : ℂ)∈interior (coreClosure (h : ℤ)) := by
      rcases lt_trichotomy |x| 1 with hx|hx|hx
      · have hil : 1< |x|⁻¹ := (one_lt_inv₀ hp).mpr hx
        have hir : |x|⁻¹<q := (inv_lt_comm₀ hp (by linarith : 0<q)).mpr hl
        have hi := ActualRegularity.interior_core_inv_mem (he _ hil hir)
        simpa only [Complex.ofReal_inv,inv_inv] using hi
      · rw [hx]
        exact WholePlaneGeometry.unit_circle_mem_interior_core hh (by simp)
      · exact he _ hx hr
    by_cases hx0 : 0≤x
    · simpa only [abs_of_nonneg hx0] using ha
    · have hn := interior_core_neg_mem ha
      simpa only [abs_of_neg (lt_of_not_ge hx0),Complex.ofReal_neg,neg_neg] using hn

end ArithmeticTopology.RealInteriorTraceAssembly
#print axioms ArithmeticTopology.RealInteriorTraceAssembly.interior_core_neg_mem
#print axioms ArithmeticTopology.RealInteriorTraceAssembly.strict_upper_bound
#print axioms ArithmeticTopology.RealInteriorTraceAssembly.real_interior_iff
