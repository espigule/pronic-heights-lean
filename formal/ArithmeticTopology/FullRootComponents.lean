import ArithmeticTopology.ReciprocalComponentFamilies
import ArithmeticTopology.WholeRootConnectedness
import ArithmeticTopology.FullRootLocalConnectedness
import Mathlib.Data.Set.Card

/-! The isolated origin and connected nonzero root closure give exactly two
components at every positive coefficient height, independently of core
connectedness. -/
noncomputable section
open Set
namespace ArithmeticTopology.FullRootComponents
open ReciprocalComponentFamilies WholeRootConnectedness

theorem zero_component {h:ℕ} (hh:1≤h) :
    connectedComponentIn (rootClosure (h:ℤ)) (0:ℂ) = {0} := by
  have hz := FullRootLocalConnectedness.zero_mem_rootClosure
    (show (1:ℤ)≤h by exact_mod_cast hh)
  apply Subset.antisymm
  · intro z hm
    by_contra hn
    have hnz : z≠0 := by simpa only [mem_singleton_iff] using hn
    obtain ⟨w,_,hw0,hwn⟩ := isPreconnected_closed_iff.mp
      (isPreconnected_connectedComponentIn (F:=rootClosure (h:ℤ)) (x:=(0:ℂ)))
      ({0}:Set ℂ) (rootClosure (h:ℤ) \ {0}) isClosed_singleton
      (nonzero_rootClosure_isCompact h).isClosed
      (by intro w hw; by_cases hw0:w=0
          · exact Or.inl (by simpa using hw0)
          · exact Or.inr ⟨connectedComponentIn_subset _ _ hw,by simpa only [mem_singleton_iff] using hw0⟩)
      ⟨0,mem_connectedComponentIn hz,by simp⟩
      ⟨z,hm,connectedComponentIn_subset _ _ hm,by simpa only [mem_singleton_iff] using hnz⟩
    exact hwn.2 hw0
  · intro z hz0
    simpa only [mem_singleton_iff.mp hz0] using mem_connectedComponentIn hz

theorem nonzero_component {h:ℕ} (hh:1≤h) {z:ℂ}
    (hz:z∈rootClosure (h:ℤ) \ {0}) :
    connectedComponentIn (rootClosure (h:ℤ)) z = rootClosure (h:ℤ) \ {0} := by
  apply Subset.antisymm
  · intro w hw
    refine ⟨connectedComponentIn_subset _ _ hw,?_⟩
    intro hw0
    have h0 : (0:ℂ)∈connectedComponentIn (rootClosure (h:ℤ)) z :=
      mem_singleton_iff.mp hw0 ▸ hw
    have he := (connectedComponentIn_eq h0).trans (zero_component hh)
    exact hz.2 (he ▸ mem_connectedComponentIn hz.1)
  · exact (nonzero_rootClosure_connected hh).isPreconnected.subset_connectedComponentIn
      hz (fun _ hm=>hm.1)

theorem components_eq {h:ℕ} (hh:1≤h) :
    components (rootClosure (h:ℤ)) = {{0},rootClosure (h:ℤ) \ {0}} := by
  ext B
  constructor
  · rintro ⟨z,hz,rfl⟩
    by_cases hz0:z=0
    · rw [hz0,zero_component hh]
      simp
    · rw [nonzero_component hh ⟨hz,by simpa only [mem_singleton_iff] using hz0⟩]
      simp
  · rintro (he|he)
    · refine ⟨0,FullRootLocalConnectedness.zero_mem_rootClosure
        (show (1:ℤ)≤h by exact_mod_cast hh),?_⟩
      exact (zero_component hh).trans he.symm
    · have hb : B = rootClosure (h:ℤ) \ {0} := mem_singleton_iff.mp he
      obtain ⟨z,hz⟩ := (nonzero_rootClosure_connected hh).nonempty
      exact ⟨z,hz.1,(nonzero_component hh hz).trans hb.symm⟩

theorem exactly_two_components {h:ℕ} (hh:1≤h) :
    (components (rootClosure (h:ℤ))).Finite ∧
    (components (rootClosure (h:ℤ))).ncard = 2 := by
  rw [components_eq hh]
  refine ⟨Set.toFinite _,?_⟩
  have hn : ({0}:Set ℂ) ≠ rootClosure (h:ℤ) \ {0} := by
    intro he
    have H : (0:ℂ)∈rootClosure (h:ℤ) \ {0} := he ▸ (by simp)
    exact H.2 (by simp)
  simp [hn]

end ArithmeticTopology.FullRootComponents
#print axioms ArithmeticTopology.FullRootComponents.zero_component
#print axioms ArithmeticTopology.FullRootComponents.nonzero_component
#print axioms ArithmeticTopology.FullRootComponents.components_eq
#print axioms ArithmeticTopology.FullRootComponents.exactly_two_components
