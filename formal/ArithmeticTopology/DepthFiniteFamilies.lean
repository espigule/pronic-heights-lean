import ArithmeticTopology.FiniteSymbolicDepth

noncomputable section
namespace ArithmeticTopology.DepthFiniteFamilies
open Set BoundedEscapeChecker FiniteArcAlgebra FiniteArcInventory CoveredGraphSeparator
open SymmetricFiniteArcs ExactCertificateDepths FiniteSymbolicDepth CorePrefixExclusion

def HasDepthFamily (h : ℤ) (k bound : ℕ) : Prop :=
  1≤h ∧ ∃arcs : List Arc, arcs.length≤k ∧ (∀a∈arcs,Valid a) ∧ (∀a∈arcs,Exterior a) ∧
    HasDepth h.toNat bound arcs ∧ HasCoveredRightSeparator h arcs

theorem depth_excluded {h : ℤ} (hh:1≤h) {bound:ℕ} {arcs:List Arc}
    (hd:HasDepth h.toNat bound arcs) {a:Arc} (ha:a∈arcs) {t:ℝ} (ht:t∈Icc 0 1)
    {z:ℂ} (hx:z.re=arcX a t) (hT:z.im^2=arcT a t) : z∉coreClosure h := by
  obtain ⟨N,hN,hr,he⟩ := hd a ha t ht z hx hT
  have hn : (h.toNat:ℤ)=h := Int.toNat_of_nonneg (by omega)
  have hpos : 1≤h.toNat := by omega
  simpa only [hn] using escapes_not_mem_core hpos hr he

theorem b01_family {h : ℤ} (hl : 23≤h) (hu : h≤23) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB01_arcs,by decide +kernel,BoundedSeparatorB01_valid,BoundedSeparatorB01_exterior,
    depth_mono_height (by omega) BoundedSeparatorB01_depth,FiniteCoveredSeparators.b01_covered hl hu⟩

theorem b02_family {h : ℤ} (hl : 24≤h) (hu : h≤25) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB02_arcs,by decide +kernel,BoundedSeparatorB02_valid,BoundedSeparatorB02_exterior,
    depth_mono_height (by omega) BoundedSeparatorB02_depth,FiniteCoveredSeparators.b02_covered hl hu⟩

theorem b03_family {h : ℤ} (hl : 34≤h) (hu : h≤35) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB03_arcs,by decide +kernel,BoundedSeparatorB03_valid,BoundedSeparatorB03_exterior,
    depth_mono_height (by omega) BoundedSeparatorB03_depth,FiniteCoveredSeparators.b03_covered hl hu⟩

theorem b04_family {h : ℤ} (hl : 36≤h) (hu : h≤36) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB04_arcs,by decide +kernel,BoundedSeparatorB04_valid,BoundedSeparatorB04_exterior,
    depth_mono_height (by omega) BoundedSeparatorB04_depth,FiniteCoveredSeparators.b04_covered hl hu⟩

theorem b05_family {h : ℤ} (hl : 47≤h) (hu : h≤49) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB05_arcs,by decide +kernel,BoundedSeparatorB05_valid,BoundedSeparatorB05_exterior,
    depth_mono_height (by omega) BoundedSeparatorB05_depth,FiniteCoveredSeparators.b05_covered hl hu⟩

theorem b06_family {h : ℤ} (hl : 62≤h) (hu : h≤64) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB06_arcs,by decide +kernel,BoundedSeparatorB06_valid,BoundedSeparatorB06_exterior,
    depth_mono_height (by omega) BoundedSeparatorB06_depth,FiniteCoveredSeparators.b06_covered hl hu⟩

theorem b07_family {h : ℤ} (hl : 79≤h) (hu : h≤81) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB07_arcs,by decide +kernel,BoundedSeparatorB07_valid,BoundedSeparatorB07_exterior,
    depth_mono_height (by omega) BoundedSeparatorB07_depth,FiniteCoveredSeparators.b07_covered hl hu⟩

theorem b08_family {h : ℤ} (hl : 98≤h) (hu : h≤98) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB08_arcs,by decide +kernel,BoundedSeparatorB08_valid,BoundedSeparatorB08_exterior,
    depth_mono_height (by omega) BoundedSeparatorB08_depth,FiniteCoveredSeparators.b08_covered hl hu⟩

theorem b09_family {h : ℤ} (hl : 99≤h) (hu : h≤100) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB09_arcs,by decide +kernel,BoundedSeparatorB09_valid,BoundedSeparatorB09_exterior,
    depth_mono_height (by omega) BoundedSeparatorB09_depth,FiniteCoveredSeparators.b09_covered hl hu⟩

theorem b10_family {h : ℤ} (hl : 119≤h) (hu : h≤121) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB10_arcs,by decide +kernel,BoundedSeparatorB10_valid,BoundedSeparatorB10_exterior,
    depth_mono_height (by omega) BoundedSeparatorB10_depth,FiniteCoveredSeparators.b10_covered hl hu⟩

theorem b11_family {h : ℤ} (hl : 142≤h) (hu : h≤144) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB11_arcs,by decide +kernel,BoundedSeparatorB11_valid,BoundedSeparatorB11_exterior,
    depth_mono_height (by omega) BoundedSeparatorB11_depth,FiniteCoveredSeparators.b11_covered hl hu⟩

theorem b12_family {h : ℤ} (hl : 167≤h) (hu : h≤169) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB12_arcs,by decide +kernel,BoundedSeparatorB12_valid,BoundedSeparatorB12_exterior,
    depth_mono_height (by omega) BoundedSeparatorB12_depth,FiniteCoveredSeparators.b12_covered hl hu⟩

theorem b13_family {h : ℤ} (hl : 194≤h) (hu : h≤196) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB13_arcs,by decide +kernel,BoundedSeparatorB13_valid,BoundedSeparatorB13_exterior,
    depth_mono_height (by omega) BoundedSeparatorB13_depth,FiniteCoveredSeparators.b13_covered hl hu⟩

theorem b14_family {h : ℤ} (hl : 223≤h) (hu : h≤225) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB14_arcs,by decide +kernel,BoundedSeparatorB14_valid,BoundedSeparatorB14_exterior,
    depth_mono_height (by omega) BoundedSeparatorB14_depth,FiniteCoveredSeparators.b14_covered hl hu⟩

theorem b15_family {h : ℤ} (hl : 254≤h) (hu : h≤256) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB15_arcs,by decide +kernel,BoundedSeparatorB15_valid,BoundedSeparatorB15_exterior,
    depth_mono_height (by omega) BoundedSeparatorB15_depth,FiniteCoveredSeparators.b15_covered hl hu⟩

theorem b16_family {h : ℤ} (hl : 287≤h) (hu : h≤289) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB16_arcs,by decide +kernel,BoundedSeparatorB16_valid,BoundedSeparatorB16_exterior,
    depth_mono_height (by omega) BoundedSeparatorB16_depth,FiniteCoveredSeparators.b16_covered hl hu⟩

theorem b17_family {h : ℤ} (hl : 322≤h) (hu : h≤324) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB17_arcs,by decide +kernel,BoundedSeparatorB17_valid,BoundedSeparatorB17_exterior,
    depth_mono_height (by omega) BoundedSeparatorB17_depth,FiniteCoveredSeparators.b17_covered hl hu⟩

theorem b18_family {h : ℤ} (hl : 359≤h) (hu : h≤361) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB18_arcs,by decide +kernel,BoundedSeparatorB18_valid,BoundedSeparatorB18_exterior,
    depth_mono_height (by omega) BoundedSeparatorB18_depth,FiniteCoveredSeparators.b18_covered hl hu⟩

theorem b19_family {h : ℤ} (hl : 398≤h) (hu : h≤400) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB19_arcs,by decide +kernel,BoundedSeparatorB19_valid,BoundedSeparatorB19_exterior,
    depth_mono_height (by omega) BoundedSeparatorB19_depth,FiniteCoveredSeparators.b19_covered hl hu⟩

theorem b20_family {h : ℤ} (hl : 439≤h) (hu : h≤441) : HasDepthFamily h 4 6 := by
  exact ⟨by omega,BoundedSeparatorB20_arcs,by decide +kernel,BoundedSeparatorB20_valid,BoundedSeparatorB20_exterior,
    depth_mono_height (by omega) BoundedSeparatorB20_depth,FiniteCoveredSeparators.b20_covered hl hu⟩

theorem bounded_family (h q : ℤ) (hq : 5≤q) (hQ : q≤21)
    (hl : q^2-2≤h) (hu : h≤q^2) : HasDepthFamily h 4 6 := by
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

theorem height3_family : HasDepthFamily 3 4 7 := by
  exact ⟨by norm_num,SmallSeparatorBarrier4_arcs,by decide +kernel,SmallSeparatorBarrier4_valid,SmallSeparatorBarrier4_exterior,
    SmallSeparatorBarrier4_depth,SmallCoveredSeparators.height3_covered⟩

theorem height4_family : HasDepthFamily 4 4 7 := by
  exact ⟨by norm_num,SmallSeparatorBarrier5_arcs,by decide +kernel,SmallSeparatorBarrier5_valid,SmallSeparatorBarrier5_exterior,
    SmallSeparatorBarrier5_depth,SmallCoveredSeparators.height4_covered⟩

theorem height5_family : HasDepthFamily 5 4 7 := by
  exact ⟨by norm_num,SmallSeparatorBarrier6_arcs,by decide +kernel,SmallSeparatorBarrier6_valid,SmallSeparatorBarrier6_exterior,
    SmallSeparatorBarrier6_depth,SmallCoveredSeparators.height5_covered⟩

theorem height8_family : HasDepthFamily 8 4 6 := by
  exact ⟨by norm_num,SmallSeparatorBarrier9_arcs,by decide +kernel,SmallSeparatorBarrier9_valid,SmallSeparatorBarrier9_exterior,
    SmallSeparatorBarrier9_depth,SmallCoveredSeparators.height8_covered⟩

theorem height9_family : HasDepthFamily 9 4 6 := by
  exact ⟨by norm_num,SmallSeparatorBarrier10_arcs,by decide +kernel,SmallSeparatorBarrier10_valid,SmallSeparatorBarrier10_exterior,
    SmallSeparatorBarrier10_depth,SmallCoveredSeparators.height9_covered⟩

theorem height13_family : HasDepthFamily 13 4 6 := by
  exact ⟨by norm_num,SmallSeparatorS14_arcs,by decide +kernel,SmallSeparatorS14_valid,SmallSeparatorS14_exterior,
    SmallSeparatorS14_depth,SmallCoveredSeparators.s14_covered⟩

theorem height14_family : HasDepthFamily 14 4 6 := by
  exact ⟨by norm_num,SmallSeparatorS15_arcs,by decide +kernel,SmallSeparatorS15_valid,SmallSeparatorS15_exterior,
    SmallSeparatorS15_depth,SmallCoveredSeparators.s15_covered⟩

theorem height15_family : HasDepthFamily 15 4 6 := by
  exact ⟨by norm_num,SmallSeparatorS16_arcs,by decide +kernel,SmallSeparatorS16_valid,SmallSeparatorS16_exterior,
    SmallSeparatorS16_depth,SmallCoveredSeparators.s16_covered⟩

theorem height16_family : HasDepthFamily 16 4 6 := by
  exact ⟨by norm_num,SmallSeparatorS17_arcs,by decide +kernel,SmallSeparatorS17_valid,SmallSeparatorS17_exterior,
    SmallSeparatorS17_depth,SmallCoveredSeparators.s17_covered⟩

theorem small_family {h : ℤ} (hh : h=3 ∨ h=4 ∨ h=5) : HasDepthFamily h 4 7 := by
  rcases hh with rfl|rfl|rfl
  · exact height3_family
  · exact height4_family
  · exact height5_family

theorem medium_family {h : ℤ} (hh : h=8 ∨ h=9 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16) : HasDepthFamily h 4 6 := by
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · exact height8_family
  · exact height9_family
  · exact height13_family
  · exact height14_family
  · exact height15_family
  · exact height16_family

theorem binary_family : HasDepthFamily 1 9 35 := by
  exact ⟨by norm_num,binaryArcs,by decide +kernel,binary_valid,binary_exterior,
    binary_depth,BinaryCoveredSeparator.binary_covered⟩

theorem depth_family_curves {h : ℤ} {k bound : ℕ} (hf : HasDepthFamily h k bound) :
    ∃u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
      u⊆{z:ℂ | 1<z.re} ∧ (∃z∈coreClosure h,z∈u) ∧
      ∃outer inner : List (ℝ→ℂ), outer.length≤4*k ∧ inner.length≤8*k ∧
        (∀γ∈outer,HasDegreeArc γ 2) ∧ (∀γ∈inner,HasDegreeArc γ 4) ∧
        (∀γ∈outer,∀t∈Icc (0:ℝ) 1,γ t∉coreClosure h ∧ HasSymbolicDepth h.toNat bound (γ t)) ∧
        (∀γ∈inner,∀t∈Icc (0:ℝ) 1,γ t∉coreClosure h ∧ HasSymbolicDepth h.toNat bound (γ t)) ∧
        (∀z∈frontier u,Covered outer z ∧ Covered outer (-z) ∧
          Covered inner z ∧ Covered inner (-z) ∧ Covered inner z⁻¹ ∧ Covered inner (-(z⁻¹))) := by
  obtain ⟨hh,arcs,hnum,hvalid,hext,hdepth,u,hu,hf,hr,hw,hcover⟩ := hf
  have hex : ∀a∈arcs,∀t∈Icc (0:ℝ) 1,∀z:ℂ,z.re=arcX a t → z.im^2=arcT a t → z∉coreClosure h :=
    fun _ ha _ ht _ hx hT=>depth_excluded hh hdepth ha ht hx hT
  refine ⟨u,hu,hf,hr,hw,exteriorCurves arcs,globalCurves arcs,?_,?_,
    fun _ hγ=>exterior_degree hvalid hγ,fun _ hγ=>global_degree hvalid hext hγ,
    fun _ hγ _ ht=>⟨exterior_excluded hvalid hex hγ ht,exterior_depth hvalid hdepth hγ ht⟩,
    fun _ hγ _ ht=>⟨global_excluded hvalid hex hγ ht,global_depth hvalid hdepth hγ ht⟩,?_⟩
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

end ArithmeticTopology.DepthFiniteFamilies
#print axioms ArithmeticTopology.DepthFiniteFamilies.depth_family_curves
#print axioms ArithmeticTopology.DepthFiniteFamilies.bounded_family
