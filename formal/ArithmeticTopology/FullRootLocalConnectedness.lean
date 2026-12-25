import ArithmeticTopology.WholePlaneLocalConnectedness

/-! Unconditional local connectedness of the full bounded-height root closure. -/
noncomputable section
open Set Polynomial
namespace ArithmeticTopology.FullRootLocalConnectedness
open AntennaRetraction WholePlaneLocalConnectedness QuotientLocalConnectedness

theorem zero_mem_rootClosure {h : ℤ} (hh : 1≤h) : (0:ℂ)∈rootClosure h := by
  apply subset_closure
  refine ⟨X,Polynomial.X_ne_zero,?_,by simp⟩
  intro k
  by_cases hk : k=1
  · simp [hk,hh]
  · simp [Polynomial.coeff_X,hk,Ne.symm hk]
    omega

theorem rootClosure_eq_reciprocal_union {h : ℕ} (hh : 1≤h) :
    rootClosure (h:ℤ)=closedExteriorRoots (h:ℤ) ∪
      (fun z:ℂ => z⁻¹) '' closedExteriorRoots (h:ℤ) ∪ {0} := by
  apply Subset.antisymm
  · intro z hz
    by_cases hz0 : z=0
    · exact Or.inr (by simpa using hz0)
    · by_cases hn : 1≤‖z‖
      · exact Or.inl (Or.inl ⟨hz,hn⟩)
      · refine Or.inl (Or.inr ⟨z⁻¹,⟨(rootClosure_inv_iff (h:ℤ) z).mpr hz,?_⟩,inv_inv z⟩)
        change 1≤‖z⁻¹‖
        rw [norm_inv]
        exact ((one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr (lt_of_not_ge hn)).le
  · rintro z ((hz|⟨w,hw,rfl⟩)|hz)
    · exact hz.1
    · exact (rootClosure_inv_iff (h:ℤ) w).mpr hw.1
    · have he : z=0 := mem_singleton_iff.mp hz
      subst z
      exact zero_mem_rootClosure (by exact_mod_cast hh)

/-- Local connectedness concerns the full closure in the complex plane,
including its isolated zero and both sides of the unit circle. -/
theorem rootClosure_locallyConnected {h : ℕ} (hh : 1≤h) :
    LocallyConnectedSpace (rootClosure (h:ℤ)) := by
  have hE := closedExteriorRoots_isCompact h
  have hL := closedExteriorRoots_locallyConnected hh
  have hi : ContinuousOn (fun z:ℂ => z⁻¹) (closedExteriorRoots (h:ℤ)) := by
    apply continuousOn_inv₀.mono
    intro z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz.2)
  have hI := hE.image_of_continuousOn hi
  have hLI := compact_image hE hL _ hi
  rw [rootClosure_eq_reciprocal_union hh]
  exact compact_union (hE.union hI) isCompact_singleton
    (compact_union hE hI hL hLI) (inferInstance : LocallyConnectedSpace ({0}:Set ℂ))

end ArithmeticTopology.FullRootLocalConnectedness
#print axioms ArithmeticTopology.FullRootLocalConnectedness.zero_mem_rootClosure
#print axioms ArithmeticTopology.FullRootLocalConnectedness.rootClosure_eq_reciprocal_union
#print axioms ArithmeticTopology.FullRootLocalConnectedness.rootClosure_locallyConnected
