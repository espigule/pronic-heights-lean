import ArithmeticTopology.WholeAntennaDeformation
import ArithmeticTopology.WholeRootConnectedness
import ArithmeticTopology.FullRootLocalConnectedness

noncomputable section
open Set
namespace ArithmeticTopology.FullAntennaDeformation
open WholeAntennaDeformation Classification

def deform (h:ℤ) (a:ℝ) (p:ℝ × ℂ) : ℂ :=
  if p.2=0 then 0 else WholeAntennaDeformation.deform h a p

theorem continuous {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (htrace:∀x:ℝ,1≤|x|→((x:ℂ)∈coreClosure (h:ℤ)↔|x|≤a)) :
    ContinuousOn (deform (h:ℤ) a) (Icc (0:ℝ) 1 ×ˢ rootClosure (h:ℤ)) := by
  have hn : IsClosed (nonzeroRoots (h:ℤ)) := by
    simpa [nonzeroRoots,diff_eq] using
      (WholeRootConnectedness.nonzero_rootClosure_isCompact h).isClosed
  have hA : IsClosed (Icc (0:ℝ) 1 ×ˢ nonzeroRoots (h:ℤ)) := isClosed_Icc.prod hn
  have hB : IsClosed (Icc (0:ℝ) 1 ×ˢ ({0}:Set ℂ)) := isClosed_Icc.prod isClosed_singleton
  have hcA : ContinuousOn (deform (h:ℤ) a) (Icc (0:ℝ) 1 ×ˢ nonzeroRoots (h:ℤ)) := by
    apply (WholeAntennaDeformation.continuous hh ha htrace).congr
    intro p hp
    simp only [deform,if_neg hp.2.2]
  have hcB : ContinuousOn (deform (h:ℤ) a) (Icc (0:ℝ) 1 ×ˢ ({0}:Set ℂ)) := by
    apply (continuousOn_const : ContinuousOn (fun _:ℝ × ℂ => (0:ℂ)) _).congr
    intro p hp
    simp [deform,mem_singleton_iff.mp hp.2]
  apply (ContinuousOn.union_isClosed hA hB hcA hcB).mono
  intro p hp
  by_cases hz:p.2=0
  · exact Or.inr ⟨hp.1,mem_singleton_iff.mpr hz⟩
  · exact Or.inl ⟨hp.1,hp.2,hz⟩

theorem strong_deformation {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (htrace:∀x:ℝ,1≤|x|→((x:ℂ)∈coreClosure (h:ℤ)↔|x|≤a)) :
    coreClosure (h:ℤ)∪{0}⊆rootClosure (h:ℤ) ∧
    ∃H:ℝ × ℂ → ℂ, ContinuousOn H (Icc (0:ℝ) 1 ×ˢ rootClosure (h:ℤ)) ∧
      (∀z∈rootClosure (h:ℤ),H (0,z)=z) ∧
      (∀z∈rootClosure (h:ℤ),H (1,z)∈coreClosure (h:ℤ)∪{0}) ∧
      (∀t∈Icc (0:ℝ) 1,∀z∈rootClosure (h:ℤ),H (t,z)∈rootClosure (h:ℤ)) ∧
      (∀t∈Icc (0:ℝ) 1,∀z∈coreClosure (h:ℤ)∪{0},H (t,z)=z) := by
  have hzmem : (0:ℂ)∈rootClosure (h:ℤ) :=
    FullRootLocalConnectedness.zero_mem_rootClosure (by exact_mod_cast hh)
  refine ⟨?_,deform (h:ℤ) a,continuous hh ha htrace,?_,?_,?_,?_⟩
  · rintro z (hz|hz)
    · exact GeometricInputs.core_subset_rootClosure _ hz
    · simpa only [mem_singleton_iff.mp hz] using hzmem
  · intro z _
    by_cases hz:z=0
    · simp [deform,hz]
    · simp [deform,hz,WholeAntennaDeformation.deform,AntennaDeformation.homotopy]
  · intro z hz
    by_cases hz0:z=0
    · simp [deform,hz0]
    · rw [deform,if_neg hz0]
      exact Or.inl (WholeAntennaDeformation.at_one ha htrace ⟨hz,hz0⟩)
  · intro t ht z hz
    by_cases hz0:z=0
    · simpa [deform,hz0] using hzmem
    · rw [deform,if_neg hz0]
      exact (WholeAntennaDeformation.mem_nonzero hh ha htrace ht ⟨hz,hz0⟩).1
  · intro t _ z hz
    rcases hz with hz|hz
    · have hn:z≠0 := fun he=>zero_not_mem_core (by positivity) (he ▸ hz)
      rw [deform,if_neg hn]
      exact WholeAntennaDeformation.fixes_core hh hz
    · simp [deform,mem_singleton_iff.mp hz]
end ArithmeticTopology.FullAntennaDeformation
#print axioms ArithmeticTopology.FullAntennaDeformation.continuous
#print axioms ArithmeticTopology.FullAntennaDeformation.strong_deformation
