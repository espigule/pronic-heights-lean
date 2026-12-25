import ArithmeticTopology.BivariateBernstein

/-! Exact bivariate homogeneous traces, linked to actual integer digit words. -/
namespace ArithmeticTopology.BivariateTraceChecker
open BivariateInteger

structure State where
  scale : Poly
  p : Poly
  v : Poly

def initial : State := ⟨[[1]],[[1]],[[1]]⟩
def step (N D:Poly) (s:State) (digit:Poly) : State :=
  let k := mul s.scale D
  let p := add (mul N s.p) (scale (-1) (mul digit k))
  ⟨k,p,add (mul N s.v) p⟩
def run (N D:Poly) (s:State) : List Poly → State
  | [] => s
  | d::ds => run N D (step N D s d) ds

def vMargin (H N D:Poly) (s:State) (sign:ℤ) : Poly :=
  add (add (mul (add (scale 2 H) [[1]]) (mul s.scale (pow D 2)))
    (scale (-2) (mul N (mul s.scale D))))
    (scale (2*sign) (mul (pow N 2) s.v))
def sMargin (H N D:Poly) (s:State) (sign:ℤ) : Poly :=
  add (mul (add (scale 2 H) [[1]]) (mul s.scale D))
    (scale (2*sign) (mul N (add s.p s.v)))

def check (H N D:Poly) (digits:List Poly) (degree:ℕ)
    (cvp cvm csp csm:Poly) : Bool :=
  let s := run N D initial digits
  BivariateBernstein.nonnegative cvp && BivariateBernstein.nonnegative cvm &&
  BivariateBernstein.nonnegative csp && BivariateBernstein.nonnegative csm &&
  BivariateBernstein.equal (vMargin H N D s 1) (BivariateBernstein.certificate degree cvp) &&
  BivariateBernstein.equal (vMargin H N D s (-1)) (BivariateBernstein.certificate degree cvm) &&
  BivariateBernstein.equal (sMargin H N D s 1) (BivariateBernstein.certificate degree csp) &&
  BivariateBernstein.equal (sMargin H N D s (-1)) (BivariateBernstein.certificate degree csm)

noncomputable section
def Represents (s:State) (r:ℝ×ℝ) (k t:ℝ) : Prop :=
  eval s.p k t=eval s.scale k t*r.1 ∧ eval s.v k t=eval s.scale k t*r.2

private theorem step_represents {N D:Poly} {x k t:ℝ}
    (hcoord:eval N k t=eval D k t*x) {s:State} {r:ℝ×ℝ}
    (hs:Represents s r k t) {a:Poly} {d:ℤ} (hd:eval a k t=(d:ℝ)) :
    Represents (step N D s a) (CentralWords.step x r d) k t := by
  rcases hs with ⟨hp,hv⟩
  constructor <;> simp only [step,eval_add,eval_mul,eval_scale,hp,hv,hcoord,hd]
    <;> dsimp [CentralWords.step] <;> push_cast <;> ring

theorem run_represents {N D:Poly} {x k t:ℝ}
    (hcoord:eval N k t=eval D k t*x) {digits:List Poly} {word:List ℤ}
    (hds:List.Forall₂ (fun (a:Poly) (d:ℤ)=>eval a k t=(d:ℝ)) digits word)
    {s:State} {r:ℝ×ℝ} (hs:Represents s r k t) :
    Represents (run N D s digits) (CentralWords.run x r word) k t := by
  induction hds generalizing s r with
  | nil => exact hs
  | cons ha ht ih => exact ih (step_represents hcoord hs ha)

private theorem run_scale_pos {N D:Poly} {k t:ℝ} (hd:0<eval D k t)
    (digits:List Poly) {s:State} (hs:0<eval s.scale k t) :
    0<eval (run N D s digits).scale k t := by
  induction digits generalizing s with
  | nil => exact hs
  | cons a ds ih =>
    apply ih
    change 0<eval (mul s.scale D) k t
    rw [eval_mul]
    exact mul_pos hs hd

private theorem vMargin_eval {H N D:Poly} {s:State} {r:ℝ×ℝ} {x k t:ℝ}
    (hc:eval N k t=eval D k t*x) (hs:Represents s r k t) (sign:ℤ) :
    eval (vMargin H N D s sign) k t=eval D k t^2*eval s.scale k t*
      (2*eval H k t+1-2*x+(sign:ℝ)*2*x^2*r.2) := by
  rcases hs with ⟨hp,hv⟩
  simp only [vMargin,eval_add,eval_scale,eval_mul,eval_pow,eval,ueval,hv,hc]
  push_cast
  ring

private theorem sMargin_eval {H N D:Poly} {s:State} {r:ℝ×ℝ} {x k t:ℝ}
    (hc:eval N k t=eval D k t*x) (hs:Represents s r k t) (sign:ℤ) :
    eval (sMargin H N D s sign) k t=eval D k t*eval s.scale k t*
      (2*eval H k t+1+(sign:ℝ)*2*x*(r.1+r.2)) := by
  rcases hs with ⟨hp,hv⟩
  simp only [sMargin,eval_add,eval_scale,eval_mul,eval,ueval,hp,hv,hc]
  push_cast
  ring

/-- A literal polynomial certificate proves all four genuine trace margins. -/
theorem check_sound (H N D:Poly) (digits:List Poly) (degree:ℕ)
    (cvp cvm csp csm:Poly) (hcheck:check H N D digits degree cvp cvm csp csm=true)
    {q:ℤ} {x k t:ℝ} {word:List ℤ} (hk:0≤k) (ht0:0≤t) (ht1:t≤1)
    (hd:0<eval D k t) (hc:eval N k t=eval D k t*x)
    (hh:eval H k t=(q:ℝ)*(q-1))
    (hds:List.Forall₂ (fun (a:Poly) (d:ℤ)=>eval a k t=(d:ℝ)) digits word) :
    0<ShortWordMargins.marginV q x word 1 ∧
    0<ShortWordMargins.marginV q x word (-1) ∧
    0<ShortWordMargins.marginS q x word 1 ∧
    0<ShortWordMargins.marginS q x word (-1) := by
  simp only [check,Bool.and_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨hp,hm⟩,hsp⟩,hsm⟩,ep⟩,em⟩,esp⟩,esm⟩ := hcheck
  let s := run N D initial digits
  have hs : Represents s (CentralWords.run x (1,1) word) k t :=
    run_represents hc hds (by constructor <;> simp [Represents,initial,eval,ueval])
  have hscale : 0<eval s.scale k t := run_scale_pos hd digits (by simp [initial,eval,ueval])
  have hvfactor : 0<eval D k t^2*eval s.scale k t := mul_pos (sq_pos_of_pos hd) hscale
  have hsfactor : 0<eval D k t*eval s.scale k t := mul_pos hd hscale
  have pos (p c:Poly) (hc0:BivariateBernstein.nonnegative c=true)
      (he:BivariateBernstein.equal p (BivariateBernstein.certificate degree c)=true) :
      0<eval p k t := by
    rw [BivariateBernstein.equal_sound he k t]
    exact BivariateBernstein.certificate_pos degree c hc0 hk ht0 ht1
  have h1 := pos _ _ hp ep
  have h2 := pos _ _ hm em
  have h3 := pos _ _ hsp esp
  have h4 := pos _ _ hsm esm
  rw [vMargin_eval hc hs,hh] at h1 h2
  rw [sMargin_eval hc hs,hh] at h3 h4
  have h1' := (mul_pos_iff_of_pos_left hvfactor).mp h1
  have h2' := (mul_pos_iff_of_pos_left hvfactor).mp h2
  have h3' := (mul_pos_iff_of_pos_left hsfactor).mp h3
  have h4' := (mul_pos_iff_of_pos_left hsfactor).mp h4
  exact ⟨by simpa [ShortWordMargins.marginV] using h1',
    by simpa [ShortWordMargins.marginV] using h2',
    by simpa [ShortWordMargins.marginS] using h3',
    by simpa [ShortWordMargins.marginS] using h4'⟩

end
end ArithmeticTopology.BivariateTraceChecker
#print axioms ArithmeticTopology.BivariateTraceChecker.run_represents
#print axioms ArithmeticTopology.BivariateTraceChecker.check_sound
