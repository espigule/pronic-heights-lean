import ArithmeticTopology.ReciprocalComponentCount
import ArithmeticTopology.WholePlaneGeometry
import ArithmeticTopology.AntennaDeformation

noncomputable section
open Set
namespace ArithmeticTopology.ExteriorComponentCollar
open Classification AntennaDeformation ReciprocalComponentFamilies

def push (r:ℝ) (z:ℂ) : ℂ := (max r ‖z‖ / ‖z‖) • z

theorem push_fixed {r:ℝ} {z:ℂ} (hz:z≠0) (hr:r≤‖z‖) : push r z=z := by
  simp [push,max_eq_right hr,div_self (norm_ne_zero_iff.mpr hz)]

theorem push_norm {r:ℝ} (hr:0≤r) {z:ℂ} (hz:z≠0) : ‖push r z‖=max r ‖z‖ := by
  rw [push,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (le_max_iff.mpr (Or.inl hr)) (norm_nonneg z))]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)

theorem push_continuous {S:Set ℂ} (hS:(0:ℂ)∉S) (r:ℝ) : ContinuousOn (push r) S := by
  exact (((continuous_const.max continuous_norm).continuousOn.div continuous_norm.continuousOn
    (fun z hz => norm_ne_zero_iff.mpr (fun he => hS (he ▸ hz)))).smul continuous_id.continuousOn)

theorem push_mem {h:ℕ} (hh:1≤h) {r:ℝ} (hr:1<r) (hR:r≤4/3)
    {z:ℂ} (hz:z∈closedExteriorCore (h:ℤ)) : push r z∈exteriorCore (h:ℤ) := by
  have hnz:z≠0 := by intro he; exact zero_not_mem_core (by positivity) (he ▸ hz.1)
  by_cases hn:r≤‖z‖
  · rw [push_fixed hnz hn]
    exact ⟨hz.1,hr.trans_le hn⟩
  · have hn':‖push r z‖=r := (push_norm (by linarith) hnz).trans (max_eq_left (le_of_not_ge hn))
    refine ⟨interior_subset (WholePlaneGeometry.annulus_mem_interior_core hh ?_ ?_),by simpa [hn'] using hr⟩
    · have hH:1<(h:ℝ)+1 := by exact_mod_cast (show 1<h+1 by omega)
      have hi:=inv_lt_one_of_one_lt₀ hH
      rw [hn']
      nlinarith
    · have hhR:(1:ℝ)≤h := by exact_mod_cast hh
      rw [hn']
      nlinarith

/-- The annular collar prevents the unit circle from joining distinct
components of the open exterior. -/
theorem component_inter_eq {h:ℕ} (hh:1≤h) {z:ℂ} (hz:z∈exteriorCore (h:ℤ)) :
    connectedComponentIn (closedExteriorCore (h:ℤ)) z ∩ exteriorCore (h:ℤ) =
      connectedComponentIn (exteriorCore (h:ℤ)) z := by
  apply Subset.antisymm
  · rintro w ⟨hw,hwK⟩
    let r:ℝ := (1+min (4/3) (min ‖z‖ ‖w‖))/2
    have hm:1<min (4/3:ℝ) (min ‖z‖ ‖w‖) := lt_min (by norm_num) (lt_min hz.2 hwK.2)
    have hr:1<r := by dsimp [r]; linarith
    have hrm:r≤min (4/3) (min ‖z‖ ‖w‖) := by dsimp [r]; linarith
    have hR:r≤4/3 := hrm.trans (min_le_left _ _)
    have hrz:r≤‖z‖ := hrm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hrw:r≤‖w‖ := hrm.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hz0:z≠0 := by intro he; exact zero_not_mem_core (by positivity) (he ▸ hz.1)
    have hw0:w≠0 := by intro he; exact zero_not_mem_core (by positivity) (he ▸ hwK.1)
    have hc:ContinuousOn (push r) (connectedComponentIn (closedExteriorCore (h:ℤ)) z) :=
      push_continuous (fun h0 => by
        have H: (0:ℂ)∈closedExteriorCore (h:ℤ) := connectedComponentIn_subset _ _ h0
        exact zero_not_mem_core (by positivity) H.1) r
    have hsub:push r '' connectedComponentIn (closedExteriorCore (h:ℤ)) z ⊆ exteriorCore (h:ℤ) := by
      rintro _ ⟨u,hu,rfl⟩
      exact push_mem hh hr hR (connectedComponentIn_subset _ _ hu)
    have hp := (isPreconnected_connectedComponentIn.image (push r) hc).subset_connectedComponentIn
      (show z∈push r '' connectedComponentIn (closedExteriorCore (h:ℤ)) z from
        ⟨z,mem_connectedComponentIn (show z∈closedExteriorCore (h:ℤ) from ⟨hz.1,(show 1<‖z‖ from hz.2).le⟩),push_fixed hz0 hrz⟩) hsub
    exact hp ⟨w,hw,push_fixed hw0 hrw⟩
  · intro w hw
    exact ⟨connectedComponentIn_mono z (show exteriorCore (h:ℤ) ⊆ closedExteriorCore (h:ℤ) from fun u hu => ⟨hu.1,(show 1<‖u‖ from hu.2).le⟩) hw,
      connectedComponentIn_subset _ _ hw⟩

/-- Every closed-exterior component contains an open-exterior point. -/
theorem component_meets_open {h:ℕ} (hh:1≤h) {z:ℂ} (hz:z∈closedExteriorCore (h:ℤ)) :
    (connectedComponentIn (closedExteriorCore (h:ℤ)) z ∩ exteriorCore (h:ℤ)).Nonempty := by
  by_cases hn:1<‖z‖
  · exact ⟨z,mem_connectedComponentIn hz,⟨hz.1,hn⟩⟩
  have hzn:‖z‖=1 := le_antisymm (le_of_not_gt hn) hz.2
  let f:ℝ→ℂ := fun t => t • z
  have hnorm (t:ℝ) (ht:0≤t) : ‖f t‖=t := by simp [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,hzn]
  have hsub:f '' Icc (1:ℝ) (4/3) ⊆ closedExteriorCore (h:ℤ) := by
    rintro _ ⟨t,ht,rfl⟩
    have ht0:0≤t := by linarith [ht.1]
    refine ⟨interior_subset (WholePlaneGeometry.annulus_mem_interior_core hh ?_ ?_),by simpa [hnorm t ht0] using ht.1⟩
    · have hH:1<(h:ℝ)+1 := by exact_mod_cast (show 1<h+1 by omega)
      have hi:=inv_lt_one_of_one_lt₀ hH
      rw [hnorm t ht0]
      nlinarith [ht.1]
    · have hhR:(1:ℝ)≤h := by exact_mod_cast hh
      rw [hnorm t ht0]
      nlinarith [ht.1,ht.2]
  have hc := (isPreconnected_Icc.image f (continuous_id.smul continuous_const).continuousOn).subset_connectedComponentIn
    (show z∈f '' Icc (1:ℝ) (4/3) from ⟨1,by norm_num,by simp [f]⟩) hsub
  refine ⟨f (4/3),hc ⟨4/3,by norm_num,rfl⟩,⟨(hsub ⟨4/3,by norm_num,rfl⟩).1,?_⟩⟩
  change 1<‖f (4/3)‖
  rw [hnorm (4/3) (by norm_num)]
  norm_num
end ArithmeticTopology.ExteriorComponentCollar
#print axioms ArithmeticTopology.ExteriorComponentCollar.push_fixed
#print axioms ArithmeticTopology.ExteriorComponentCollar.push_norm
#print axioms ArithmeticTopology.ExteriorComponentCollar.push_continuous
#print axioms ArithmeticTopology.ExteriorComponentCollar.push_mem
#print axioms ArithmeticTopology.ExteriorComponentCollar.component_inter_eq
#print axioms ArithmeticTopology.ExteriorComponentCollar.component_meets_open
