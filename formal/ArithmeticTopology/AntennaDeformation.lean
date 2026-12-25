import ArithmeticTopology.AntennaRetraction
import ArithmeticTopology.RealSlice

/-! The explicit strong deformation of the actual open exterior parameter
locus onto its actual core, under the exact signed real-trace hypothesis. -/
noncomputable section
open Set
namespace ArithmeticTopology.AntennaDeformation
open AntennaRetraction Classification

def exteriorRoots (h : ℤ) : Set ℂ := rootClosure h ∩ {z | 1 < ‖z‖}
def exteriorCore (h : ℤ) : Set ℂ := coreClosure h ∩ {z | 1 < ‖z‖}

def homotopy (h : ℤ) (a : ℝ) (p : ℝ × ℂ) : ℂ :=
  ((1-p.1 : ℝ) : ℂ)*p.2 + (p.1 : ℂ)*retract h a p.2

private theorem mix_between {a x t : ℝ} (hax : a ≤ x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a ≤ (1-t)*x+t*a ∧ (1-t)*x+t*a ≤ x := by
  constructor <;> nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hax),
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hax)]

theorem homotopy_fixes_core {h : ℤ} {a t : ℝ} {z : ℂ}
    (hz : z ∈ closedExteriorCore h) : homotopy h a (t,z) = z := by
  simp only [homotopy,retract,if_pos hz]
  push_cast
  ring

theorem homotopy_continuous {h : ℤ} {a : ℝ} (ha : 1 < a)
    (htrace : ∀ x : ℝ, 1 ≤ |x| → ((x : ℂ) ∈ coreClosure h ↔ |x| ≤ a)) :
    ContinuousOn (homotopy h a) (Icc (0:ℝ) 1 ×ˢ exteriorRoots h) := by
  have hr : ContinuousOn (fun p : ℝ × ℂ => retract h a p.2)
      (Icc (0:ℝ) 1 ×ˢ exteriorRoots h) :=
    (continuousOn_retract ha.le htrace).comp continuous_snd.continuousOn
      (fun p hp => ⟨hp.2.1,(show 1 < ‖p.2‖ from hp.2.2).le⟩)
  have ht : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_fst
  have hs : Continuous (fun p : ℝ × ℂ => ((1-p.1:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)
  exact (hs.continuousOn.mul continuous_snd.continuousOn).add (ht.continuousOn.mul hr)

/-- The homotopy remains inside the actual open exterior locus. On either
antenna it is a segment between two points of the same signed real interval. -/
theorem homotopy_mem_exterior {h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha : 1 < a)
    (htrace : ∀ x : ℝ, 1 ≤ |x| → ((x : ℂ) ∈ coreClosure (h:ℤ) ↔ |x| ≤ a))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) {z : ℂ} (hz : z ∈ exteriorRoots (h:ℤ)) :
    homotopy (h:ℤ) a (t,z) ∈ exteriorRoots (h:ℤ) := by
  by_cases hc : z ∈ closedExteriorCore (h:ℤ)
  · rw [homotopy_fixes_core hc]
    exact hz
  have hi : z.im = 0 := by
    by_contra hn
    exact hc ⟨GeometricInputs.nonreal_rootClosure_mem_core hz.1 hn,(show 1 < ‖z‖ from hz.2).le⟩
  have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
  have heNorm : ‖z‖ = |z.re| := by rw [he]; simp
  have hx : 1 < |z.re| := by rw [← heNorm]; exact hz.2
  have hroot : (z.re : ℂ) ∈ rootClosure (h:ℤ) := he ▸ hz.1
  have hbound := (RealSlice.exterior_real_root_iff hh hx).mp hroot
  have hax : a < |z.re| := by
    apply lt_of_not_ge
    intro hle
    exact hc ⟨he.symm ▸ (htrace z.re hx.le).mpr hle,(show 1 < ‖z‖ from hz.2).le⟩
  by_cases hs : 0 ≤ z.re
  · have hax' : a ≤ z.re := by simpa [abs_of_nonneg hs] using hax.le
    let u : ℝ := (1-t)*z.re+t*a
    have hu := mix_between hax' ht.1 ht.2
    have hu1 : 1 < u := ha.trans_le hu.1
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    have hval : homotopy (h:ℤ) a (t,z) = (u : ℂ) := by
      apply Complex.ext <;> simp [homotopy,retract,hc,hs,hi,u]
    rw [hval]
    have habs : 1 < |u| := by simpa [abs_of_pos hu0] using hu1
    refine ⟨(RealSlice.exterior_real_root_iff hh habs).mpr ?_,?_⟩
    · rw [abs_of_pos hu0]
      exact hu.2.trans (by simpa [abs_of_nonneg hs] using hbound)
    · simpa [Real.norm_eq_abs] using habs
  · have hs' : z.re < 0 := lt_of_not_ge hs
    have hax' : a ≤ -z.re := by simpa [abs_of_neg hs'] using hax.le
    let u : ℝ := (1-t)*(-z.re)+t*a
    have hu := mix_between hax' ht.1 ht.2
    have hu1 : 1 < u := ha.trans_le hu.1
    have hu0 : 0 < u := lt_trans zero_lt_one hu1
    have hval : homotopy (h:ℤ) a (t,z) = ((-u : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [homotopy,retract,hc,hs,hi,u]
      ring
    rw [hval]
    have habs : 1 < |-u| := by simpa [abs_of_pos hu0] using hu1
    refine ⟨(RealSlice.exterior_real_root_iff hh habs).mpr ?_,?_⟩
    · rw [abs_neg,abs_of_pos hu0]
      exact hu.2.trans (by simpa [abs_of_neg hs'] using hbound)
    · simpa [Real.norm_eq_abs] using habs

/-- All defining clauses of a strong deformation retraction are supplied for
the actual open exterior sets, including joint continuity and pointwise fixing. -/
theorem strong_deformation_exterior {h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha : 1 < a)
    (htrace : ∀ x : ℝ, 1 ≤ |x| → ((x : ℂ) ∈ coreClosure (h:ℤ) ↔ |x| ≤ a)) :
    exteriorCore (h:ℤ) ⊆ exteriorRoots (h:ℤ) ∧
    ∃ H : ℝ × ℂ → ℂ,
      ContinuousOn H (Icc (0:ℝ) 1 ×ˢ exteriorRoots (h:ℤ)) ∧
      (∀ z ∈ exteriorRoots (h:ℤ), H (0,z) = z) ∧
      (∀ z ∈ exteriorRoots (h:ℤ), H (1,z) ∈ exteriorCore (h:ℤ)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ exteriorRoots (h:ℤ), H (t,z) ∈ exteriorRoots (h:ℤ)) ∧
      (∀ t ∈ Icc (0:ℝ) 1, ∀ z ∈ exteriorCore (h:ℤ), H (t,z) = z) := by
  refine ⟨fun z hz => ⟨GeometricInputs.core_subset_rootClosure (h:ℤ) hz.1,hz.2⟩,
    homotopy (h:ℤ) a,homotopy_continuous ha htrace,?_,?_,?_,?_⟩
  · intro z _
    simp [homotopy]
  · intro z hz
    have hc : retract (h:ℤ) a z ∈ closedExteriorCore (h:ℤ) := by
      rw [← retract_image ha.le htrace]
      exact mem_image_of_mem _ ⟨hz.1,(show 1 < ‖z‖ from hz.2).le⟩
    have hm := homotopy_mem_exterior hh ha htrace (t:=1) (by simp) hz
    simpa [homotopy] using (show homotopy (h:ℤ) a (1,z) ∈ exteriorCore (h:ℤ) from
      ⟨by simpa [homotopy] using hc.1,hm.2⟩)
  · exact fun t ht z hz => homotopy_mem_exterior hh ha htrace ht hz
  · intro t _ z hz
    exact homotopy_fixes_core ⟨hz.1,(show 1 < ‖z‖ from hz.2).le⟩

end ArithmeticTopology.AntennaDeformation
#print axioms ArithmeticTopology.AntennaDeformation.homotopy_fixes_core
#print axioms ArithmeticTopology.AntennaDeformation.homotopy_continuous
#print axioms ArithmeticTopology.AntennaDeformation.homotopy_mem_exterior
#print axioms ArithmeticTopology.AntennaDeformation.strong_deformation_exterior
