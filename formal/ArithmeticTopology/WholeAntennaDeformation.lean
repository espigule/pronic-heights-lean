import ArithmeticTopology.ClosedAntennaDeformation

noncomputable section
open Set
namespace ArithmeticTopology.WholeAntennaDeformation
open AntennaRetraction AntennaDeformation Classification

def nonzeroRoots (h:ℤ) : Set ℂ := rootClosure h ∩ {z|z≠0}
def deform (h:ℤ) (a:ℝ) (p:ℝ × ℂ) : ℂ :=
  if 1≤‖p.2‖ then homotopy h a p else (homotopy h a (p.1,p.2⁻¹))⁻¹

private theorem inv_closed {h:ℤ} {z:ℂ} (hz:z∈nonzeroRoots h) (hn:‖z‖≤1) :
    z⁻¹∈closedExteriorRoots h := by
  refine ⟨(rootClosure_inv_iff h z).mpr hz.1,?_⟩
  change 1≤‖z⁻¹‖
  rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hz.2)]
  exact hn

theorem fixes_core {h:ℕ} (hh:1≤h) {a t:ℝ} {z:ℂ}
    (hz:z∈coreClosure (h:ℤ)) : deform (h:ℤ) a (t,z)=z := by
  unfold deform
  split_ifs with hn
  · exact homotopy_fixes_core ⟨hz,hn⟩
  · have hz0 : z≠0 := fun he=>zero_not_mem_core (by positivity) (he ▸ hz)
    have hi : z⁻¹∈closedExteriorCore (h:ℤ) := by
      refine ⟨(coreClosure_inv_iff (h:ℤ) z).mpr hz,?_⟩
      change 1≤‖z⁻¹‖
      rw [norm_inv,one_le_inv₀ (norm_pos_iff.mpr hz0)]
      exact (lt_of_not_ge hn).le
    rw [homotopy_fixes_core hi,inv_inv]

theorem continuous {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (htrace:∀x:ℝ,1≤|x|→((x:ℂ)∈coreClosure (h:ℤ)↔|x|≤a)) :
    ContinuousOn (deform (h:ℤ) a) (Icc (0:ℝ) 1 ×ˢ nonzeroRoots (h:ℤ)) := by
  let S := Icc (0:ℝ) 1 ×ˢ nonzeroRoots (h:ℤ)
  have hc := ClosedAntennaDeformation.continuous ha htrace
  have hnclosed : IsClosed {p:ℝ × ℂ | 1≤‖p.2‖} :=
    isClosed_le continuous_const (continuous_norm.comp continuous_snd)
  have hsmall : closure {p:ℝ × ℂ | ¬1≤‖p.2‖} ⊆ {p:ℝ × ℂ | ‖p.2‖≤1} :=
    closure_minimal (fun _ hp=>(lt_of_not_ge hp).le)
      (isClosed_le (continuous_norm.comp continuous_snd) continuous_const)
  change ContinuousOn (fun p:ℝ × ℂ =>if 1≤‖p.2‖ then homotopy (h:ℤ) a p
    else (homotopy (h:ℤ) a (p.1,p.2⁻¹))⁻¹) S
  apply ContinuousOn.if
  · intro p hp
    have hn : ‖p.2‖=1 :=
      (frontier_le_subset_eq continuous_const (continuous_norm.comp continuous_snd) hp.2).symm
    have hz : p.2∈closedExteriorCore (h:ℤ) :=
      ⟨interior_subset (WholePlaneGeometry.unit_circle_mem_interior_core hh hn),hn.ge⟩
    have hi : p.2⁻¹∈closedExteriorCore (h:ℤ) :=
      ⟨(coreClosure_inv_iff (h:ℤ) p.2).mpr hz.1,by simp [norm_inv,hn]⟩
    rw [homotopy_fixes_core hz,homotopy_fixes_core hi,inv_inv]
  · apply hc.mono
    intro p hp
    exact ⟨hp.1.1,hp.1.2.1,by simpa only [hnclosed.closure_eq] using hp.2⟩
  · have hcmap : ContinuousOn (fun p:ℝ × ℂ =>(p.1,p.2⁻¹))
        (S∩closure {p:ℝ × ℂ | ¬1≤‖p.2‖}) := by
      exact continuous_fst.continuousOn.prodMk
        (continuous_snd.continuousOn.inv₀ (fun _ hp=>hp.1.2.2))
    have hm : MapsTo (fun p:ℝ × ℂ =>(p.1,p.2⁻¹))
        (S∩closure {p:ℝ × ℂ | ¬1≤‖p.2‖})
        (Icc (0:ℝ) 1 ×ˢ closedExteriorRoots (h:ℤ)) := by
      intro p hp
      exact ⟨hp.1.1,inv_closed hp.1.2 (hsmall hp.2)⟩
    apply (hc.comp hcmap hm).inv₀
    intro p hp
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
      (ClosedAntennaDeformation.mem_closed hh ha htrace (hm hp).1 (hm hp).2).2)

theorem mem_nonzero {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (htrace:∀x:ℝ,1≤|x|→((x:ℂ)∈coreClosure (h:ℤ)↔|x|≤a))
    {t:ℝ}(ht:t∈Icc (0:ℝ) 1){z:ℂ}(hz:z∈nonzeroRoots (h:ℤ)) :
    deform (h:ℤ) a (t,z)∈nonzeroRoots (h:ℤ) := by
  unfold deform
  split_ifs with hn
  · have hm:=ClosedAntennaDeformation.mem_closed hh ha htrace ht ⟨hz.1,hn⟩
    exact ⟨hm.1,norm_pos_iff.mp (zero_lt_one.trans_le hm.2)⟩
  · have hm:=ClosedAntennaDeformation.mem_closed hh ha htrace ht
      (inv_closed hz (lt_of_not_ge hn).le)
    exact ⟨(rootClosure_inv_iff (h:ℤ) _).mpr hm.1,
      inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans_le hm.2))⟩

theorem at_one {h:ℕ} {a:ℝ} (ha:1<a)
    (htrace:∀x:ℝ,1≤|x|→((x:ℂ)∈coreClosure (h:ℤ)↔|x|≤a))
    {z:ℂ}(hz:z∈nonzeroRoots (h:ℤ)) : deform (h:ℤ) a (1,z)∈coreClosure (h:ℤ) := by
  unfold deform
  split_ifs with hn
  · exact (ClosedAntennaDeformation.at_one ha htrace ⟨hz.1,hn⟩).1
  · exact (coreClosure_inv_iff (h:ℤ) _).mpr
      (ClosedAntennaDeformation.at_one ha htrace (inv_closed hz (lt_of_not_ge hn).le)).1

theorem strong_deformation {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (htrace:∀x:ℝ,1≤|x|→((x:ℂ)∈coreClosure (h:ℤ)↔|x|≤a)) :
    coreClosure (h:ℤ)⊆nonzeroRoots (h:ℤ) ∧
    ∃H:ℝ × ℂ → ℂ, ContinuousOn H (Icc (0:ℝ) 1 ×ˢ nonzeroRoots (h:ℤ)) ∧
      (∀z∈nonzeroRoots (h:ℤ),H (0,z)=z) ∧
      (∀z∈nonzeroRoots (h:ℤ),H (1,z)∈coreClosure (h:ℤ)) ∧
      (∀t∈Icc (0:ℝ) 1,∀z∈nonzeroRoots (h:ℤ),H (t,z)∈nonzeroRoots (h:ℤ)) ∧
      (∀t∈Icc (0:ℝ) 1,∀z∈coreClosure (h:ℤ),H (t,z)=z) := by
  refine ⟨fun z hz=>⟨GeometricInputs.core_subset_rootClosure _ hz,
    fun he=>zero_not_mem_core (by positivity) (he ▸ hz)⟩,
    deform (h:ℤ) a,continuous hh ha htrace,?_,?_,?_,?_⟩
  · intro z _
    simp [deform,homotopy]
  · exact fun _ hz=>at_one ha htrace hz
  · exact fun _ ht _ hz=>mem_nonzero hh ha htrace ht hz
  · exact fun _ _ _ hz=>fixes_core hh hz
end ArithmeticTopology.WholeAntennaDeformation
#print axioms ArithmeticTopology.WholeAntennaDeformation.fixes_core
#print axioms ArithmeticTopology.WholeAntennaDeformation.continuous
#print axioms ArithmeticTopology.WholeAntennaDeformation.mem_nonzero
#print axioms ArithmeticTopology.WholeAntennaDeformation.at_one
#print axioms ArithmeticTopology.WholeAntennaDeformation.strong_deformation
