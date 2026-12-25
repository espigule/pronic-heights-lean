import ArithmeticTopology.GenericReciprocalLemma

noncomputable section
open Set
namespace ArithmeticTopology.GenericCentralCollar
open GenericReciprocalGeometry GenericReciprocalFamilies GenericReciprocalCollar
open GenericReciprocalGluing GenericReciprocalLemma GenericOpenComponents

theorem collar_mem_centralOpen {D:Set ℂ} (hD:Facts D) {b:ℝ}
    (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D)
    {z:ℂ} (hz:1<‖z‖) (hzb:‖z‖<b) : z∈centralOpen D := by
  have hz0:z≠0 := by intro he;norm_num [he] at hz
  let w:ℂ := ‖z‖⁻¹ • z
  have hwn:‖w‖=1 := by
    simp only [w,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)
  have hwc:w∈connectedComponentIn (GenericReciprocalGeometry.exterior D) (1:ℂ) :=
    circle_subset_exterior_central hD hwn
  let f:ℝ→ℂ := fun t=>t • w
  have hnorm (t:ℝ) (ht:0≤t) : ‖f t‖=t := by
    simp [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hwn]
  have hsub:f '' Icc (1:ℝ) ‖z‖ ⊆ GenericReciprocalGeometry.exterior D := by
    rintro _ ⟨t,ht,rfl⟩
    have ht0:0≤t := by linarith [ht.1]
    refine ⟨?_,by simpa [hnorm t ht0] using ht.1⟩
    by_cases he:t=1
    · exact hD.circle (by simpa [hnorm t ht0] using he)
    · exact hcollar _ (by rw [hnorm t ht0];exact lt_of_le_of_ne ht.1 (Ne.symm he))
        (by rw [hnorm t ht0];exact ht.2.trans_lt hzb)
  have hfz:f ‖z‖=z := by
    change ‖z‖ • (‖z‖⁻¹ • z) = z
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0),one_smul]
  have hc := (isPreconnected_Icc.image f (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
    (show w∈f '' Icc (1:ℝ) ‖z‖ from ⟨1,⟨le_rfl,hz.le⟩,by simp [f]⟩) hsub
  have hm:z∈connectedComponentIn (GenericReciprocalGeometry.exterior D) w :=
    hc ⟨‖z‖,⟨hz.le,le_rfl⟩,hfz⟩
  refine ⟨?_,⟨hcollar z hz hzb,hz⟩⟩
  rwa [←connectedComponentIn_eq hwc] at hm

/-- The designated exterior component is precisely the one containing the
annular collar appearing in the manuscript statement. -/
theorem collar_subset_central {K:Set ℂ} {b:ℝ} (hK:ExteriorFacts K b) :
    {z:ℂ | 1<‖z‖ ∧ ‖z‖<b} ⊆ central K := by
  intro z hz
  exact collar_mem_centralOpen (glued_facts hK)
    (fun z hl hr=>glued_collar hK hl hr) hz.1 hz.2

end ArithmeticTopology.GenericCentralCollar
#print axioms ArithmeticTopology.GenericCentralCollar.collar_mem_centralOpen
#print axioms ArithmeticTopology.GenericCentralCollar.collar_subset_central
