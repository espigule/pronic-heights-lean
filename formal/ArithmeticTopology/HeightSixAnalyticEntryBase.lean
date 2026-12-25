import ArithmeticTopology.HeightSixAnalyticWords
import ArithmeticTopology.LinearHalfplaneCertificate

namespace ArithmeticTopology.HeightSixAnalyticEntry
open BivariateInteger HeightSixAnalyticWords

def entryP (ds : List ℤ) : Uni := uadd (upow [0,1] ds.length) (uscale (-1) (dPoly ds))
def entryV (ds : List ℤ) : Uni :=
  uadd (uscale (ds.length+1 : ℕ) (upow [0,1] ds.length)) (uscale (-1) (ePoly ds))
def boundP (ds : List ℤ) (sign : ℤ) : Uni :=
  uadd (uadd (uscale 3000 [-1,1]) (uscale (-10) [1,-2,1]))
    (uscale (sign*1000) (umul (entryP ds) [1,-2,1]))
def boundV (ds : List ℤ) (sign : ℤ) : Uni :=
  uadd (uadd [2000] (uscale (-11) [1,-2,1]))
    (uscale (sign*1000) (umul (entryV ds) [1,-2,1]))

noncomputable section

theorem eval_entryP (ds : List ℤ) (x : ℝ) :
    ueval (entryP ds) x = (CentralWords.run x (1,1) ds).1 := by
  rw [word_formula]
  simp only [entryP,ueval_add,ueval_pow,ueval_scale,ueval]
  push_cast
  ring

theorem eval_entryV (ds : List ℤ) (x : ℝ) :
    ueval (entryV ds) x = (CentralWords.run x (1,1) ds).2 := by
  rw [word_formula]
  simp only [entryV,ueval_add,ueval_pow,ueval_scale,ueval]
  push_cast
  ring

theorem eval_boundP (ds : List ℤ) (sign : ℤ) (x : ℝ) :
    ueval (boundP ds sign) x = 3000*(x-1)-10*(x-1)^2+
      (sign:ℝ)*1000*(CentralWords.run x (1,1) ds).1*(x-1)^2 := by
  simp only [boundP,ueval_add,ueval_scale,ueval_mul,eval_entryP,ueval]
  push_cast
  ring

theorem eval_boundV (ds : List ℤ) (sign : ℤ) (x : ℝ) :
    ueval (boundV ds sign) x = 2000-11*(x-1)^2+
      (sign:ℝ)*1000*(CentralWords.run x (1,1) ds).2*(x-1)^2 := by
  simp only [boundV,ueval_add,ueval_scale,ueval_mul,eval_entryV,ueval]
  push_cast
  ring

/-- Four checked polynomial inequalities give a literal square entry buffer. -/
theorem entry_buffer {x : ℝ} (hx : 1 < x) (ds : List ℤ)
    (hp : 0 ≤ ueval (boundP ds 1) x) (hm : 0 ≤ ueval (boundP ds (-1)) x)
    (vp : 0 ≤ ueval (boundV ds 1) x) (vm : 0 ≤ ueval (boundV ds (-1)) x) :
    ∀ t : ℝ × ℝ, HeightSixJetPerturbation.close ((1:ℝ)/100) t
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d:ℝ)) ds (1,1)) → t ∈ K x := by
  rw [eval_boundP] at hp hm
  rw [eval_boundV] at vp vm
  norm_num only [Int.cast_one,Int.cast_neg,one_mul,neg_mul] at hp hm vp vm
  have hr : 0 < x-1 := by linarith
  have hr2 : 0 < (x-1)^2 := sq_pos_of_pos hr
  have heP : (3/(x-1))*(x-1)^2 = 3*(x-1) := by field_simp; ring
  have heV : (2/(x-1)^2)*(x-1)^2 = 2 := by field_simp
  have hPlo : -(3/(x-1)-1/100) ≤ (CentralWords.run x (1,1) ds).1 := by
    apply (mul_le_mul_right hr2).mp
    nlinarith
  have hPhi : (CentralWords.run x (1,1) ds).1 ≤ 3/(x-1)-1/100 := by
    apply (mul_le_mul_right hr2).mp
    nlinarith
  have hVlo : -(2/(x-1)^2-1/1000-1/100) ≤ (CentralWords.run x (1,1) ds).2 := by
    apply (mul_le_mul_right hr2).mp
    nlinarith
  have hVhi : (CentralWords.run x (1,1) ds).2 ≤ 2/(x-1)^2-1/1000-1/100 := by
    apply (mul_le_mul_right hr2).mp
    nlinarith
  intro t ht
  rw [run_eq] at ht
  obtain ⟨htP,htV⟩ := ht
  have htp := abs_le.mp htP
  have htv := abs_le.mp htV
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end
end ArithmeticTopology.HeightSixAnalyticEntry
#print axioms ArithmeticTopology.HeightSixAnalyticEntry.eval_entryP
#print axioms ArithmeticTopology.HeightSixAnalyticEntry.eval_entryV
#print axioms ArithmeticTopology.HeightSixAnalyticEntry.eval_boundP
#print axioms ArithmeticTopology.HeightSixAnalyticEntry.eval_boundV
#print axioms ArithmeticTopology.HeightSixAnalyticEntry.entry_buffer
