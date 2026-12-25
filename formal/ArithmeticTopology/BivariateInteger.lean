import ArithmeticTopology.ShortWordModel

/-! Executable integer polynomial arithmetic in two real parameters. -/
namespace ArithmeticTopology.BivariateInteger
abbrev Uni := List ℤ
abbrev Poly := List Uni

def uadd : Uni → Uni → Uni
  | [], q => q
  | p, [] => p
  | a::p,b::q => (a+b)::uadd p q
def uscale (a:ℤ) (p:Uni) : Uni := p.map (a*·)
def umul : Uni → Uni → Uni
  | [], _ => []
  | a::p,q => uadd (uscale a q) (0::umul p q)
def upow (p:Uni) : ℕ → Uni
  | 0 => [1]
  | n+1 => umul p (upow p n)
def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a::p,b::q => uadd a b::add p q
def scale (a:ℤ) (p:Poly) : Poly := p.map (uscale a)
def rowMul (a:Uni) (p:Poly) : Poly := p.map (umul a)
def mul : Poly → Poly → Poly
  | [], _ => []
  | a::p,q => add (rowMul a q) ([]::mul p q)
def pow (p:Poly) : ℕ → Poly
  | 0 => [[1]]
  | n+1 => mul p (pow p n)

noncomputable section
def ueval : Uni → ℝ → ℝ
  | [], _ => 0
  | a::p,t => (a:ℝ)+t*ueval p t
def eval : Poly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | a::p,k,t => ueval a t+k*eval p k t

theorem ueval_add (p q:Uni) (t:ℝ) : ueval (uadd p q) t=ueval p t+ueval q t := by
  induction p generalizing q with
  | nil => simp [uadd,ueval]
  | cons a p ih =>
    cases q with
    | nil => simp [uadd,ueval]
    | cons b q => simp only [uadd,ueval,ih,Int.cast_add]; ring

theorem ueval_scale (a:ℤ) (p:Uni) (t:ℝ) : ueval (uscale a p) t=(a:ℝ)*ueval p t := by
  induction p with
  | nil => simp [uscale,ueval]
  | cons b p ih => simp only [uscale,List.map_cons,ueval,Int.cast_mul] at *; rw [ih]; ring

theorem ueval_mul (p q:Uni) (t:ℝ) : ueval (umul p q) t=ueval p t*ueval q t := by
  induction p with
  | nil => simp [umul,ueval]
  | cons a p ih => simp only [umul,ueval_add,ueval_scale,ueval,Int.cast_zero,zero_add,ih]; ring

theorem ueval_pow (p:Uni) (n:ℕ) (t:ℝ) : ueval (upow p n) t=(ueval p t)^n := by
  induction n with
  | zero => simp [upow,ueval]
  | succ n ih => simp only [upow,ueval_mul,ih,pow_succ]; ring

theorem eval_add (p q:Poly) (k t:ℝ) : eval (add p q) k t=eval p k t+eval q k t := by
  induction p generalizing q with
  | nil => simp [add,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [add,eval]
    | cons b q => simp only [add,eval,ueval_add,ih]; ring

theorem eval_scale (a:ℤ) (p:Poly) (k t:ℝ) : eval (scale a p) k t=(a:ℝ)*eval p k t := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih => simp only [scale,List.map_cons,eval,ueval_scale] at *; rw [ih]; ring

private theorem eval_rowMul (a:Uni) (p:Poly) (k t:ℝ) :
    eval (rowMul a p) k t=ueval a t*eval p k t := by
  induction p with
  | nil => simp [rowMul,eval]
  | cons b p ih => simp only [rowMul,List.map_cons,eval,ueval_mul] at *; rw [ih]; ring

theorem eval_mul (p q:Poly) (k t:ℝ) : eval (mul p q) k t=eval p k t*eval q k t := by
  induction p with
  | nil => simp [mul,eval]
  | cons a p ih => simp only [mul,eval_add,eval_rowMul,eval,ueval,zero_add,ih]; ring

theorem eval_pow (p:Poly) (n:ℕ) (k t:ℝ) : eval (pow p n) k t=(eval p k t)^n := by
  induction n with
  | zero => simp [pow,eval,ueval]
  | succ n ih => simp only [pow,eval_mul,ih,pow_succ]; ring

end
end ArithmeticTopology.BivariateInteger
