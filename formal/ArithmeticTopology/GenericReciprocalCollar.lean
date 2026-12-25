import ArithmeticTopology.GenericReciprocalCount
import ArithmeticTopology.ExteriorComponentCollar

noncomputable section
open Set
namespace ArithmeticTopology.GenericReciprocalCollar
open GenericReciprocalGeometry GenericReciprocalFamilies ExteriorComponentCollar

def openSide (D:Set ℂ) : Set ℂ := D ∩ {z:ℂ | 1<‖z‖}

theorem push_mem {D:Set ℂ} (hD:Facts D) {b r:ℝ} (hr:1<r) (hR:r<b)
    (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D)
    {z:ℂ} (hz:z∈GenericReciprocalGeometry.exterior D) : push r z∈openSide D := by
  have hnz:z≠0 := fun he=>hD.zero (he ▸ hz.1)
  by_cases hn:r≤‖z‖
  · rw [push_fixed hnz hn]
    exact ⟨hz.1,hr.trans_le hn⟩
  · have hn':‖push r z‖=r := (push_norm (by linarith) hnz).trans (max_eq_left (le_of_not_ge hn))
    exact ⟨hcollar _ (by simpa [hn'] using hr) (by simpa [hn'] using hR),by simpa [hn'] using hr⟩

theorem component_inter_eq {D:Set ℂ} (hD:Facts D) {b:ℝ} (hb:1<b)
    (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D)
    {z:ℂ} (hz:z∈openSide D) :
    connectedComponentIn (GenericReciprocalGeometry.exterior D) z ∩ openSide D =
      connectedComponentIn (openSide D) z := by
  apply Subset.antisymm
  · rintro w ⟨hw,hwK⟩
    let r:ℝ := (1+min ((1+b)/2) (min ‖z‖ ‖w‖))/2
    have hm:1<min ((1+b)/2) (min ‖z‖ ‖w‖) := lt_min (by linarith) (lt_min hz.2 hwK.2)
    have hr:1<r := by dsimp [r]; linarith
    have hrm:r≤min ((1+b)/2) (min ‖z‖ ‖w‖) := by dsimp [r]; linarith
    have hR:r<b := (hrm.trans (min_le_left _ _)).trans_lt (by linarith)
    have hrz:r≤‖z‖ := hrm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrw:r≤‖w‖ := hrm.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hz0:z≠0 := fun he=>hD.zero (he ▸ hz.1)
    have hw0:w≠0 := fun he=>hD.zero (he ▸ hwK.1)
    have hc:ContinuousOn (push r) (connectedComponentIn (GenericReciprocalGeometry.exterior D) z) :=
      push_continuous (fun h0 => hD.zero (connectedComponentIn_subset _ _ h0).1) r
    have hsub:push r '' connectedComponentIn (GenericReciprocalGeometry.exterior D) z ⊆ openSide D := by
      rintro _ ⟨u,hu,rfl⟩
      exact push_mem hD hr hR hcollar (connectedComponentIn_subset _ _ hu)
    have hp := (isPreconnected_connectedComponentIn.image (push r) hc).subset_connectedComponentIn
      (show z∈push r '' connectedComponentIn (GenericReciprocalGeometry.exterior D) z from
        ⟨z,mem_connectedComponentIn (show z∈GenericReciprocalGeometry.exterior D from ⟨hz.1,(show 1<‖z‖ from hz.2).le⟩),push_fixed hz0 hrz⟩) hsub
    exact hp ⟨w,hw,push_fixed hw0 hrw⟩
  · intro w hw
    exact ⟨connectedComponentIn_mono z (show openSide D ⊆ GenericReciprocalGeometry.exterior D from fun u hu => ⟨hu.1,(show 1<‖u‖ from hu.2).le⟩) hw,
      connectedComponentIn_subset _ _ hw⟩

theorem component_meets_open {D:Set ℂ} (hD:Facts D) {b:ℝ} (hb:1<b)
    (hcollar:∀z:ℂ,1<‖z‖ → ‖z‖<b → z∈D)
    {z:ℂ} (hz:z∈GenericReciprocalGeometry.exterior D) :
    (connectedComponentIn (GenericReciprocalGeometry.exterior D) z ∩ openSide D).Nonempty := by
  by_cases hn:1<‖z‖
  · exact ⟨z,mem_connectedComponentIn hz,⟨hz.1,hn⟩⟩
  have hzn:‖z‖=1 := le_antisymm (le_of_not_gt hn) hz.2
  let r:ℝ := (1+b)/2
  have hr:1<r := by dsimp [r];linarith
  have hrb:r<b := by dsimp [r];linarith
  let f:ℝ→ℂ := fun t => t • z
  have hnorm (t:ℝ) (ht:0≤t) : ‖f t‖=t := by simp [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hzn]
  have hsub:f '' Icc (1:ℝ) r ⊆ GenericReciprocalGeometry.exterior D := by
    rintro _ ⟨t,ht,rfl⟩
    have ht0:0≤t := by linarith [ht.1]
    refine ⟨?_,by simpa [hnorm t ht0] using ht.1⟩
    by_cases he:t=1
    · exact hD.circle (by simpa [hnorm t ht0] using he)
    · exact hcollar _ (by rw [hnorm t ht0];exact lt_of_le_of_ne ht.1 (Ne.symm he))
        (by rw [hnorm t ht0];exact ht.2.trans_lt hrb)
  have hc := (isPreconnected_Icc.image f (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
    (show z∈f '' Icc (1:ℝ) r from ⟨1,⟨le_rfl,hr.le⟩,by simp [f]⟩) hsub
  refine ⟨f r,hc ⟨r,⟨hr.le,le_rfl⟩,rfl⟩,⟨(hsub ⟨r,⟨hr.le,le_rfl⟩,rfl⟩).1,?_⟩⟩
  change 1<‖f r‖
  rwa [hnorm r (by linarith)]

end ArithmeticTopology.GenericReciprocalCollar
#print axioms ArithmeticTopology.GenericReciprocalCollar.push_mem
#print axioms ArithmeticTopology.GenericReciprocalCollar.component_inter_eq
#print axioms ArithmeticTopology.GenericReciprocalCollar.component_meets_open
