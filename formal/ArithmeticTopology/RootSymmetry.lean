import ArithmeticTopology.ReciprocalRoots
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Central symmetry of the actual bounded-height polynomial root sets. -/
noncomputable section
open Polynomial Set
namespace ArithmeticTopology.RootSymmetry

theorem heightBound_comp_neg_X {h : ℤ} {p : ℤ[X]} (hp : HeightBound h p) :
    HeightBound h (p.comp (-X)) := by
  intro k
  have he : (-X : ℤ[X]) = C (-1) * X := by simp
  rw [he, Polynomial.comp_C_mul_X_coeff]
  simpa [abs_mul, abs_pow] using hp k

theorem root_neg_mem {h : ℤ} {z : ℂ} (hz : z ∈ rootSet h) :
    -z ∈ rootSet h := by
  obtain ⟨p,hp,hb,hr⟩ := hz
  refine ⟨p.comp (-X),?_,heightBound_comp_neg_X hb,?_⟩
  · intro he
    have hc := congrArg (fun f : ℤ[X] => f.comp (-X)) he
    apply hp
    simpa only [Polynomial.comp_neg_X_comp_neg_X,Polynomial.zero_comp] using hc
  · simpa [Polynomial.eval₂_comp] using hr

theorem core_neg_mem {h : ℤ} {z : ℂ} (hz : z ∈ coreClosure h) :
    -z ∈ coreClosure h := by
  have hi : (fun w : ℂ => -w) '' nonrealRootSet h ⊆ nonrealRootSet h := by
    rintro w ⟨v,hv,rfl⟩
    exact ⟨root_neg_mem hv.1,by simpa using hv.2⟩
  exact closure_mono hi (mem_closure_image continuous_neg.continuousAt hz)

theorem core_neg_iff (h : ℤ) (z : ℂ) : -z ∈ coreClosure h ↔ z ∈ coreClosure h := by
  constructor
  · intro hz; simpa using core_neg_mem hz
  · exact core_neg_mem

end ArithmeticTopology.RootSymmetry
#print axioms ArithmeticTopology.RootSymmetry.heightBound_comp_neg_X
#print axioms ArithmeticTopology.RootSymmetry.root_neg_mem
#print axioms ArithmeticTopology.RootSymmetry.core_neg_mem
#print axioms ArithmeticTopology.RootSymmetry.core_neg_iff
