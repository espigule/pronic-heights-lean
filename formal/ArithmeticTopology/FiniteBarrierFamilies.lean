import ArithmeticTopology.FiniteCoveredSeparators
import ArithmeticTopology.SmallCoveredSeparators
import ArithmeticTopology.BinaryCoveredSeparator
import ArithmeticTopology.SymmetricFiniteArcs

noncomputable section
namespace ArithmeticTopology.FiniteBarrierFamilies
open Set BoundedEscapeChecker FiniteArcAlgebra FiniteArcInventory CoveredGraphSeparator SymmetricFiniteArcs

def HasFiniteFamily (h : ℤ) (k : ℕ) : Prop :=
  ∃arcs : List Arc, arcs.length≤k ∧ (∀a∈arcs,Valid a) ∧ (∀a∈arcs,Exterior a) ∧
    (∀a∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=arcX a t → z.im^2=arcT a t → z∉coreClosure h) ∧
    HasCoveredRightSeparator h arcs

theorem b01_family {h : ℤ} (hl : 23≤h) (hu : h≤23) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB01_arcs,by decide +kernel,BoundedSeparatorB01_valid,BoundedSeparatorB01_exterior,?_,FiniteCoveredSeparators.b01_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB01_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b02_family {h : ℤ} (hl : 24≤h) (hu : h≤25) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB02_arcs,by decide +kernel,BoundedSeparatorB02_valid,BoundedSeparatorB02_exterior,?_,FiniteCoveredSeparators.b02_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB02_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b03_family {h : ℤ} (hl : 34≤h) (hu : h≤35) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB03_arcs,by decide +kernel,BoundedSeparatorB03_valid,BoundedSeparatorB03_exterior,?_,FiniteCoveredSeparators.b03_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB03_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b04_family {h : ℤ} (hl : 36≤h) (hu : h≤36) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB04_arcs,by decide +kernel,BoundedSeparatorB04_valid,BoundedSeparatorB04_exterior,?_,FiniteCoveredSeparators.b04_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB04_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b05_family {h : ℤ} (hl : 47≤h) (hu : h≤49) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB05_arcs,by decide +kernel,BoundedSeparatorB05_valid,BoundedSeparatorB05_exterior,?_,FiniteCoveredSeparators.b05_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB05_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b06_family {h : ℤ} (hl : 62≤h) (hu : h≤64) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB06_arcs,by decide +kernel,BoundedSeparatorB06_valid,BoundedSeparatorB06_exterior,?_,FiniteCoveredSeparators.b06_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB06_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b07_family {h : ℤ} (hl : 79≤h) (hu : h≤81) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB07_arcs,by decide +kernel,BoundedSeparatorB07_valid,BoundedSeparatorB07_exterior,?_,FiniteCoveredSeparators.b07_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB07_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b08_family {h : ℤ} (hl : 98≤h) (hu : h≤98) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB08_arcs,by decide +kernel,BoundedSeparatorB08_valid,BoundedSeparatorB08_exterior,?_,FiniteCoveredSeparators.b08_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB08_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b09_family {h : ℤ} (hl : 99≤h) (hu : h≤100) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB09_arcs,by decide +kernel,BoundedSeparatorB09_valid,BoundedSeparatorB09_exterior,?_,FiniteCoveredSeparators.b09_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB09_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b10_family {h : ℤ} (hl : 119≤h) (hu : h≤121) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB10_arcs,by decide +kernel,BoundedSeparatorB10_valid,BoundedSeparatorB10_exterior,?_,FiniteCoveredSeparators.b10_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB10_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b11_family {h : ℤ} (hl : 142≤h) (hu : h≤144) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB11_arcs,by decide +kernel,BoundedSeparatorB11_valid,BoundedSeparatorB11_exterior,?_,FiniteCoveredSeparators.b11_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB11_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b12_family {h : ℤ} (hl : 167≤h) (hu : h≤169) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB12_arcs,by decide +kernel,BoundedSeparatorB12_valid,BoundedSeparatorB12_exterior,?_,FiniteCoveredSeparators.b12_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB12_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b13_family {h : ℤ} (hl : 194≤h) (hu : h≤196) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB13_arcs,by decide +kernel,BoundedSeparatorB13_valid,BoundedSeparatorB13_exterior,?_,FiniteCoveredSeparators.b13_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB13_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b14_family {h : ℤ} (hl : 223≤h) (hu : h≤225) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB14_arcs,by decide +kernel,BoundedSeparatorB14_valid,BoundedSeparatorB14_exterior,?_,FiniteCoveredSeparators.b14_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB14_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b15_family {h : ℤ} (hl : 254≤h) (hu : h≤256) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB15_arcs,by decide +kernel,BoundedSeparatorB15_valid,BoundedSeparatorB15_exterior,?_,FiniteCoveredSeparators.b15_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB15_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b16_family {h : ℤ} (hl : 287≤h) (hu : h≤289) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB16_arcs,by decide +kernel,BoundedSeparatorB16_valid,BoundedSeparatorB16_exterior,?_,FiniteCoveredSeparators.b16_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB16_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b17_family {h : ℤ} (hl : 322≤h) (hu : h≤324) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB17_arcs,by decide +kernel,BoundedSeparatorB17_valid,BoundedSeparatorB17_exterior,?_,FiniteCoveredSeparators.b17_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB17_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b18_family {h : ℤ} (hl : 359≤h) (hu : h≤361) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB18_arcs,by decide +kernel,BoundedSeparatorB18_valid,BoundedSeparatorB18_exterior,?_,FiniteCoveredSeparators.b18_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB18_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b19_family {h : ℤ} (hl : 398≤h) (hu : h≤400) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB19_arcs,by decide +kernel,BoundedSeparatorB19_valid,BoundedSeparatorB19_exterior,?_,FiniteCoveredSeparators.b19_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB19_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem b20_family {h : ℤ} (hl : 439≤h) (hu : h≤441) : HasFiniteFamily h 4 := by
  refine ⟨BoundedSeparatorB20_arcs,by decide +kernel,BoundedSeparatorB20_valid,BoundedSeparatorB20_exterior,?_,FiniteCoveredSeparators.b20_covered hl hu⟩
  intro arc ha t ht z hx hT hc
  exact BoundedSeparatorB20_excluded ha ht hx hT (coreClosure_mono hu hc)

theorem bounded_family (h q : ℤ) (hq : 5≤q) (hQ : q≤21)
    (hl : q^2-2≤h) (hu : h≤q^2) : HasFiniteFamily h 4 := by
  interval_cases q <;> norm_num at hl hu
  all_goals interval_cases h
  · exact b01_family (by norm_num) (by norm_num)
  · exact b02_family (by norm_num) (by norm_num)
  · exact b02_family (by norm_num) (by norm_num)
  · exact b03_family (by norm_num) (by norm_num)
  · exact b03_family (by norm_num) (by norm_num)
  · exact b04_family (by norm_num) (by norm_num)
  · exact b05_family (by norm_num) (by norm_num)
  · exact b05_family (by norm_num) (by norm_num)
  · exact b05_family (by norm_num) (by norm_num)
  · exact b06_family (by norm_num) (by norm_num)
  · exact b06_family (by norm_num) (by norm_num)
  · exact b06_family (by norm_num) (by norm_num)
  · exact b07_family (by norm_num) (by norm_num)
  · exact b07_family (by norm_num) (by norm_num)
  · exact b07_family (by norm_num) (by norm_num)
  · exact b08_family (by norm_num) (by norm_num)
  · exact b09_family (by norm_num) (by norm_num)
  · exact b09_family (by norm_num) (by norm_num)
  · exact b10_family (by norm_num) (by norm_num)
  · exact b10_family (by norm_num) (by norm_num)
  · exact b10_family (by norm_num) (by norm_num)
  · exact b11_family (by norm_num) (by norm_num)
  · exact b11_family (by norm_num) (by norm_num)
  · exact b11_family (by norm_num) (by norm_num)
  · exact b12_family (by norm_num) (by norm_num)
  · exact b12_family (by norm_num) (by norm_num)
  · exact b12_family (by norm_num) (by norm_num)
  · exact b13_family (by norm_num) (by norm_num)
  · exact b13_family (by norm_num) (by norm_num)
  · exact b13_family (by norm_num) (by norm_num)
  · exact b14_family (by norm_num) (by norm_num)
  · exact b14_family (by norm_num) (by norm_num)
  · exact b14_family (by norm_num) (by norm_num)
  · exact b15_family (by norm_num) (by norm_num)
  · exact b15_family (by norm_num) (by norm_num)
  · exact b15_family (by norm_num) (by norm_num)
  · exact b16_family (by norm_num) (by norm_num)
  · exact b16_family (by norm_num) (by norm_num)
  · exact b16_family (by norm_num) (by norm_num)
  · exact b17_family (by norm_num) (by norm_num)
  · exact b17_family (by norm_num) (by norm_num)
  · exact b17_family (by norm_num) (by norm_num)
  · exact b18_family (by norm_num) (by norm_num)
  · exact b18_family (by norm_num) (by norm_num)
  · exact b18_family (by norm_num) (by norm_num)
  · exact b19_family (by norm_num) (by norm_num)
  · exact b19_family (by norm_num) (by norm_num)
  · exact b19_family (by norm_num) (by norm_num)
  · exact b20_family (by norm_num) (by norm_num)
  · exact b20_family (by norm_num) (by norm_num)
  · exact b20_family (by norm_num) (by norm_num)

theorem height3_family : HasFiniteFamily 3 4 := by
  exact ⟨SmallSeparatorBarrier4_arcs,by decide +kernel,SmallSeparatorBarrier4_valid,SmallSeparatorBarrier4_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorBarrier4_excluded ha ht hx hT,SmallCoveredSeparators.height3_covered⟩

theorem height4_family : HasFiniteFamily 4 4 := by
  exact ⟨SmallSeparatorBarrier5_arcs,by decide +kernel,SmallSeparatorBarrier5_valid,SmallSeparatorBarrier5_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorBarrier5_excluded ha ht hx hT,SmallCoveredSeparators.height4_covered⟩

theorem height5_family : HasFiniteFamily 5 4 := by
  exact ⟨SmallSeparatorBarrier6_arcs,by decide +kernel,SmallSeparatorBarrier6_valid,SmallSeparatorBarrier6_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorBarrier6_excluded ha ht hx hT,SmallCoveredSeparators.height5_covered⟩

theorem height8_family : HasFiniteFamily 8 4 := by
  exact ⟨SmallSeparatorBarrier9_arcs,by decide +kernel,SmallSeparatorBarrier9_valid,SmallSeparatorBarrier9_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorBarrier9_excluded ha ht hx hT,SmallCoveredSeparators.height8_covered⟩

theorem height9_family : HasFiniteFamily 9 4 := by
  exact ⟨SmallSeparatorBarrier10_arcs,by decide +kernel,SmallSeparatorBarrier10_valid,SmallSeparatorBarrier10_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorBarrier10_excluded ha ht hx hT,SmallCoveredSeparators.height9_covered⟩

theorem height13_family : HasFiniteFamily 13 4 := by
  exact ⟨SmallSeparatorS14_arcs,by decide +kernel,SmallSeparatorS14_valid,SmallSeparatorS14_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorS14_excluded ha ht hx hT,SmallCoveredSeparators.s14_covered⟩

theorem height14_family : HasFiniteFamily 14 4 := by
  exact ⟨SmallSeparatorS15_arcs,by decide +kernel,SmallSeparatorS15_valid,SmallSeparatorS15_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorS15_excluded ha ht hx hT,SmallCoveredSeparators.s15_covered⟩

theorem height15_family : HasFiniteFamily 15 4 := by
  exact ⟨SmallSeparatorS16_arcs,by decide +kernel,SmallSeparatorS16_valid,SmallSeparatorS16_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorS16_excluded ha ht hx hT,SmallCoveredSeparators.s16_covered⟩

theorem height16_family : HasFiniteFamily 16 4 := by
  exact ⟨SmallSeparatorS17_arcs,by decide +kernel,SmallSeparatorS17_valid,SmallSeparatorS17_exterior,
    fun _ ha _ ht _ hx hT=>SmallSeparatorS17_excluded ha ht hx hT,SmallCoveredSeparators.s17_covered⟩

theorem small_family {h : ℤ} (hh : h=3 ∨ h=4 ∨ h=5 ∨ h=8 ∨ h=9 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16) :
    HasFiniteFamily h 4 := by
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact height3_family
  · exact height4_family
  · exact height5_family
  · exact height8_family
  · exact height9_family
  · exact height13_family
  · exact height14_family
  · exact height15_family
  · exact height16_family

theorem binary_family : HasFiniteFamily 1 9 := by
  exact ⟨binaryArcs,by decide +kernel,binary_valid,binary_exterior,
    fun _ ha _ ht _ hx hT=>binary_excluded ha ht hx hT,BinaryCoveredSeparator.binary_covered⟩

/-- Construction-preserving finite assembly: the very same open right region is
covered by the declared algebraic arcs and their negatives and reciprocals. -/
theorem finite_family_curves {h : ℤ} {k : ℕ} (hf : HasFiniteFamily h k) :
    ∃u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
      u⊆{z:ℂ | 1<z.re} ∧ (∃z∈coreClosure h,z∈u) ∧
      ∃outer inner : List (ℝ→ℂ), outer.length≤4*k ∧ inner.length≤8*k ∧
        (∀γ∈outer,HasDegreeArc γ 2) ∧ (∀γ∈inner,HasDegreeArc γ 4) ∧
        (∀γ∈outer,∀t∈Icc (0:ℝ) 1,γ t∉coreClosure h) ∧
        (∀γ∈inner,∀t∈Icc (0:ℝ) 1,γ t∉coreClosure h) ∧
        (∀z∈frontier u,Covered outer z ∧ Covered outer (-z) ∧
          Covered inner z ∧ Covered inner (-z) ∧ Covered inner z⁻¹ ∧ Covered inner (-(z⁻¹))) := by
  obtain ⟨arcs,hnum,hvalid,hext,hex,u,hu,hf,hr,hw,hcover⟩ := hf
  refine ⟨u,hu,hf,hr,hw,exteriorCurves arcs,globalCurves arcs,?_,?_,
    fun _ hγ=>exterior_degree hvalid hγ,fun _ hγ=>global_degree hvalid hext hγ,
    fun _ hγ _ ht=>exterior_excluded hvalid hex hγ ht,
    fun _ hγ _ ht=>global_excluded hvalid hex hγ ht,?_⟩
  · rw [exterior_count]
    exact Nat.mul_le_mul_left 4 hnum
  · rw [global_count]
    exact Nat.mul_le_mul_left 8 hnum
  · intro z hz
    obtain ⟨a,ha,t,ht,hx,hT⟩ := hcover z hz
    have hc := trace_covered ha ht hx hT
    have hn := negative_covered hc
    refine ⟨hc,hn,exterior_global_covered hc,exterior_global_covered hn,inverse_covered hc,?_⟩
    simpa using inverse_covered hn

end ArithmeticTopology.FiniteBarrierFamilies
#print axioms ArithmeticTopology.FiniteBarrierFamilies.bounded_family
#print axioms ArithmeticTopology.FiniteBarrierFamilies.binary_family
#print axioms ArithmeticTopology.FiniteBarrierFamilies.finite_family_curves
