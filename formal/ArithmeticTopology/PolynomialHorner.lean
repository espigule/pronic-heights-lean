import ArithmeticTopology.PolynomialDiskChecker

/-! A linear-size certificate step for exact translated polynomial coefficients. -/
noncomputable section
namespace ArithmeticTopology.PolynomialHorner

def eval : List ℂ→ℂ→ℂ
  | [],_ => 0
  | a::as,z => a+z*eval as z

def add : List ℂ→List ℂ→List ℂ
  | [],bs => bs
  | as,[] => as
  | a::as,b::bs => (a+b)::add as bs

def shiftStep (c a : ℂ) (as : List ℂ) : List ℂ := add (a::as) (as.map (c*·))

private theorem eval_add (as bs : List ℂ) (z : ℂ) :
    eval (add as bs) z=eval as z+eval bs z := by
  induction as generalizing bs with
  | nil => simp [add,eval]
  | cons a as ih =>
    cases bs with
    | nil => simp [add,eval]
    | cons b bs => simp only [add,eval,ih]; ring

private theorem eval_map (c z : ℂ) (as : List ℂ) :
    eval (as.map (c*·)) z=c*eval as z := by
  induction as with
  | nil => simp [eval]
  | cons a as ih => simp only [List.map_cons,eval,ih]; ring

/-- Checking one list equality certifies one Horner translation step. -/
theorem eval_shiftStep (c a z : ℂ) (as : List ℂ) :
    eval (shiftStep c a as) z=a+(c+z)*eval as z := by
  rw [shiftStep,eval_add,eval_map]
  simp only [eval]
  ring

end ArithmeticTopology.PolynomialHorner
#print axioms ArithmeticTopology.PolynomialHorner.eval_shiftStep
