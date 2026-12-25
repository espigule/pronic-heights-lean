import ArithmeticTopology.HeightSixShortWordControl
import ArithmeticTopology.BivariateInteger
import ArithmeticTopology.CentralWords

/-! Exact word formulas and normalized halfplanes for the trimmed height-six
control rectangle. All polynomial data reconstruct the actual digit recurrence. -/
namespace ArithmeticTopology.HeightSixAnalyticWords
open BivariateInteger

def dPoly : List ℤ → Uni
  | [] => [0]
  | d::ds => uadd (uscale d (upow [0,1] ds.length)) (dPoly ds)

def ePoly : List ℤ → Uni
  | [] => [0]
  | d::ds => uadd (uscale ((ds.length+1 : ℕ)*d) (upow [0,1] ds.length)) (ePoly ds)

def padded (p : Uni) : Uni := p ++ List.replicate (10-p.length) 0
def sourceP : Uni := umul (uscale 3000000 (upow [0,1] 7)) [-1,1]
def sourceV : Uni := umul (upow [0,1] 7) (uadd [2000000] (uscale (-1000) [1,-2,1]))
def returnP (ds : List ℤ) (sign : ℤ) : Uni :=
  umul (upow [0,1] (7-ds.length))
    (uadd (uadd (uscale 3000000 [-1,1]) (uscale (-1) [1,-2,1]))
      (uscale (sign*1000000) (umul (dPoly ds) [1,-2,1])))
def returnV (ds : List ℤ) (sign : ℤ) : Uni :=
  umul (upow [0,1] (7-ds.length))
    (uadd (uadd [2000000] (uscale (-1001) [1,-2,1]))
      (uscale (sign*1000000) (umul (ePoly ds) [1,-2,1])))

noncomputable section
open Set
def denom (x : ℝ) : ℝ := 1000000*x^7*(x-1)^2
def K (x : ℝ) : Set (ℝ × ℝ) :=
  {s | |s.1| ≤ 3/(x-1) ∧ |s.2| ≤ 2/(x-1)^2-1/1000}

theorem eval_padded (p : Uni) (x : ℝ) : ueval (padded p) x = ueval p x := by
  have hz : ∀ n : ℕ, ueval (List.replicate n 0) x = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ueval,ih]
  have ha : ∀ p : Uni, ∀ n : ℕ, ueval (p ++ List.replicate n 0) x = ueval p x := by
    intro q n
    induction q with
    | nil => simpa [ueval] using hz n
    | cons a q ih => simp only [List.cons_append,ueval,ih]
  exact ha p _

theorem word_formula (x : ℝ) (s : ℝ × ℝ) (ds : List ℤ) :
    CentralWords.run x s ds =
      (x^ds.length*s.1-ueval (dPoly ds) x,
       x^ds.length*((ds.length : ℝ)*s.1+s.2)-ueval (ePoly ds) x) := by
  induction ds generalizing s with
  | nil => simp [CentralWords.run,dPoly,ePoly,ueval]
  | cons d ds ih =>
    rw [CentralWords.run,ih]
    apply Prod.ext <;>
      simp only [CentralWords.step,dPoly,ePoly,ueval_add,ueval_scale,ueval_pow,
        ueval,Int.cast_zero,Int.cast_one,mul_zero,add_zero,zero_add,mul_one,
        List.length_cons,Nat.cast_add,Nat.cast_one,Int.cast_mul,Int.cast_natCast,
        pow_succ] <;> push_cast <;> ring

theorem run_eq (x : ℝ) (ds : List ℤ) (s : ℝ × ℝ) :
    InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d:ℝ)) ds s =
      CentralWords.run x s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih _

theorem eval_sourceP (x : ℝ) : ueval sourceP x = 3000000*x^7*(x-1) := by
  simp only [sourceP,ueval_mul,ueval_scale,ueval_pow,ueval]
  push_cast
  ring

theorem eval_sourceV (x : ℝ) :
    ueval sourceV x = x^7*(2000000-1000*(x-1)^2) := by
  simp only [sourceV,ueval_mul,ueval_add,ueval_scale,ueval_pow,ueval]
  push_cast
  ring

theorem eval_returnP (ds : List ℤ) (sign : ℤ) (x : ℝ) :
    ueval (returnP ds sign) x = x^(7-ds.length)*
      (3000000*(x-1)-(x-1)^2+(sign:ℝ)*1000000*ueval (dPoly ds) x*(x-1)^2) := by
  simp only [returnP,ueval_mul,ueval_add,ueval_scale,ueval_pow,ueval]
  push_cast
  ring

theorem eval_returnV (ds : List ℤ) (sign : ℤ) (x : ℝ) :
    ueval (returnV ds sign) x = x^(7-ds.length)*
      (2000000-1001*(x-1)^2+(sign:ℝ)*1000000*ueval (ePoly ds) x*(x-1)^2) := by
  simp only [returnV,ueval_mul,ueval_add,ueval_scale,ueval_pow,ueval]
  push_cast
  ring

theorem denom_pos {x : ℝ} (hx : 1 < x) : 0 < denom x := by
  exact mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) _))
    (sq_pos_of_pos (by linarith))

end
end ArithmeticTopology.HeightSixAnalyticWords

#print axioms ArithmeticTopology.HeightSixAnalyticWords.eval_padded
#print axioms ArithmeticTopology.HeightSixAnalyticWords.word_formula
#print axioms ArithmeticTopology.HeightSixAnalyticWords.run_eq
#print axioms ArithmeticTopology.HeightSixAnalyticWords.eval_sourceP
#print axioms ArithmeticTopology.HeightSixAnalyticWords.eval_sourceV
#print axioms ArithmeticTopology.HeightSixAnalyticWords.eval_returnP
#print axioms ArithmeticTopology.HeightSixAnalyticWords.eval_returnV
#print axioms ArithmeticTopology.HeightSixAnalyticWords.denom_pos
