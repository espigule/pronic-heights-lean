import ArithmeticTopology.HeightTwoDiamond
import ArithmeticTopology.CompactEntryChecker

/-! Computable rational normalized forms for actual height-two digit words. -/
namespace ArithmeticTopology.HeightTwoWordForms
open CompactEntryChecker CentralWords HeightTwoDiamond

structure Form where
  a : ℚ
  b : ℚ
  p : List ℚ
  deriving DecidableEq

def combine (c d : ℚ) (f g : Form) : Form :=
  ⟨c*f.a+d*g.a,c*f.b+d*g.b,addPoly (scalePoly c f.p) (scalePoly d g.p)⟩

def monomial (n : ℕ) (c : ℚ) : List ℚ := List.replicate n 0 ++ [c]
def subtractDigit (f : Form) (n : ℕ) (c : ℚ) : Form :=
  ⟨f.a,f.b,addPoly f.p (monomial n (-c))⟩
def stepForm (n : ℕ) (s : Form×Form) (d : ℤ) : Form×Form :=
  (subtractDigit (combine (3/10) (15/14) s.1 s.2) (n+1) (5*d/7),
   subtractDigit (combine (-343/750) (17/10) s.1 s.2) (n+1) (17*d/15))
def runForms (n : ℕ) (s : Form×Form) : List ℤ → Form×Form
  | [] => s
  | d::ds => runForms (n+1) (stepForm n s d) ds

def initial : Form×Form := (⟨1,0,[]⟩,⟨0,1,[]⟩)
def wordForms (ds : List ℤ) := runForms 0 initial ds

def shiftPoly (a b : ℚ) : List ℚ → List ℚ
  | [] => []
  | c::p => addPoly [c] (affineMul a b (shiftPoly a b p))

noncomputable section

def eval (f : Form) (r u v : ℝ) : ℝ := f.a*u+f.b*v+evalPoly f.p r

theorem eval_add (p q : List ℚ) (r : ℝ) :
    evalPoly (addPoly p q) r=evalPoly p r+evalPoly q r := by
  induction p generalizing q with
  | nil => simp [addPoly,evalPoly]
  | cons c p ih =>
    cases q with
    | nil => simp [addPoly,evalPoly]
    | cons d q => simp only [addPoly,evalPoly,ih,Rat.cast_add]; ring

theorem eval_scale (c : ℚ) (p : List ℚ) (r : ℝ) :
    evalPoly (scalePoly c p) r=(c:ℝ)*evalPoly p r := by
  induction p with
  | nil => simp [scalePoly,evalPoly]
  | cons d p ih => simp only [scalePoly,List.map_cons,evalPoly,Rat.cast_mul] at *; rw [ih]; ring

private theorem eval_affine (a b : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (affineMul a b p) t=((a:ℝ)+((b:ℝ)-a)*t)*evalPoly p t := by
  rw [affineMul,eval_add]
  simp only [evalPoly,Rat.cast_zero,zero_add,eval_scale,Rat.cast_sub]
  ring

/-- Substitution is reconstructed by rational list operations. -/
theorem shiftPoly_eval (a b : ℚ) (p : List ℚ) (t : ℝ) :
    evalPoly (shiftPoly a b p) t=evalPoly p ((a:ℝ)+((b:ℝ)-a)*t) := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [shiftPoly,eval_add,eval_affine,ih]
    simp only [evalPoly,mul_zero,add_zero]

theorem eval_monomial (n : ℕ) (c : ℚ) (r : ℝ) :
    evalPoly (monomial n c) r=r^n*c := by
  induction n with
  | zero => simp [monomial,evalPoly]
  | succ n ih =>
    simp only [monomial,List.replicate_succ,List.cons_append,evalPoly,Rat.cast_zero,zero_add] at *
    rw [ih,pow_succ]
    ring

theorem eval_combine (c d : ℚ) (f g : Form) (r u v : ℝ) :
    eval (combine c d f g) r u v=(c:ℝ)*eval f r u v+(d:ℝ)*eval g r u v := by
  simp only [eval,combine,eval_add,eval_scale,Rat.cast_add,Rat.cast_mul]
  ring

private theorem eval_subtract (f : Form) (n : ℕ) (c : ℚ) (r u v : ℝ) :
    eval (subtractDigit f n c) r u v=eval f r u v-r^n*c := by
  simp only [eval,subtractDigit,eval_add,eval_monomial,Rat.cast_neg]
  ring

private theorem stepForm_eval (n : ℕ) (s : Form×Form) (d : ℤ) (r u v : ℝ) :
    (eval (stepForm n s d).1 r u v,eval (stepForm n s d).2 r u v)=
      ((3/10:ℝ)*eval s.1 r u v+(15/14:ℝ)*eval s.2 r u v-r^(n+1)*(5*d/7),
       (-343/750:ℝ)*eval s.1 r u v+(17/10:ℝ)*eval s.2 r u v-r^(n+1)*(17*d/15)) := by
  simp only [stepForm,eval_subtract,eval_combine]
  push_cast
  rfl

private theorem runForms_eval (n : ℕ) (s : Form×Form) (ds : List ℤ)
    {r : ℝ} (hr : r≠0) (u v : ℝ) (z : ℝ×ℝ)
    (hs : (eval s.1 r u v,eval s.2 r u v)=
      (r^n*(coord z).1,r^n*(coord z).2)) :
    (eval (runForms n s ds).1 r u v,eval (runForms n s ds).2 r u v)=
      (r^(n+ds.length)*(coord (run r⁻¹ z ds)).1,
       r^(n+ds.length)*(coord (run r⁻¹ z ds)).2) := by
  induction ds generalizing n s z with
  | nil => simpa [runForms,run] using hs
  | cons d ds ih =>
    rw [runForms]
    have he : (eval (stepForm n s d).1 r u v,eval (stepForm n s d).2 r u v)=
        (r^(n+1)*(coord (step r⁻¹ z d)).1,r^(n+1)*(coord (step r⁻¹ z d)).2) := by
      rw [stepForm_eval,coord_step]
      have h1 := congrArg Prod.fst hs
      have h2 := congrArg Prod.snd hs
      dsimp at h1 h2 ⊢
      rw [h1,h2,pow_succ]
      apply Prod.ext <;> dsimp <;> field_simp [hr] <;> ring
    have hh := ih (n+1) (stepForm n s d) (step r⁻¹ z d) he
    simpa only [List.length_cons,run,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh

/-- The computed rational forms equal the actual word map multiplied by
its positive reciprocal scale. -/
theorem wordForms_eval (ds : List ℤ) {r : ℝ} (hr : r≠0) (u v : ℝ) :
    (eval (wordForms ds).1 r u v,eval (wordForms ds).2 r u v)=
      (r^ds.length*(coord (run r⁻¹ (state u v) ds)).1,
       r^ds.length*(coord (run r⁻¹ (state u v) ds)).2) := by
  have hh := runForms_eval 0 initial ds hr u v (state u v)
    (by simp [initial,eval,evalPoly,coord_state])
  simpa only [wordForms,Nat.zero_add] using hh

end
end ArithmeticTopology.HeightTwoWordForms
#print axioms ArithmeticTopology.HeightTwoWordForms.shiftPoly_eval
#print axioms ArithmeticTopology.HeightTwoWordForms.wordForms_eval

#print axioms ArithmeticTopology.HeightTwoWordForms.eval_add

#print axioms ArithmeticTopology.HeightTwoWordForms.eval_scale

#print axioms ArithmeticTopology.HeightTwoWordForms.eval_monomial

#print axioms ArithmeticTopology.HeightTwoWordForms.eval_combine
