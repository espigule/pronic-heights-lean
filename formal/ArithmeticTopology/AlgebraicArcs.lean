import ArithmeticTopology.SymmetricFiniteArcs
import Mathlib.Analysis.Convex.Basic

/-! Algebraic arcs with arbitrary convex real parameter domains, including
unbounded lines and parabolas. -/
noncomputable section
namespace ArithmeticTopology.AlgebraicArcs
open Set MvPolynomial ReciprocalCurveDegree

structure Arc where
  domain : Set ℝ
  parameter : ℝ → ℂ

def trace (a:Arc) : Set ℂ := a.parameter '' a.domain

def HasDegree (a:Arc) (D:ℕ) : Prop :=
  Convex ℝ a.domain ∧ ContinuousOn a.parameter a.domain ∧ InjOn a.parameter a.domain ∧
    ∃p:Bivariate,p≠0 ∧ p.totalDegree≤D ∧ ∀t∈a.domain,eval ![(a.parameter t).re,(a.parameter t).im] p=0

def ofFinite (γ:ℝ→ℂ) : Arc := ⟨Icc 0 1,γ⟩

theorem ofFinite_degree {γ:ℝ→ℂ} {D:ℕ} (h:SymmetricFiniteArcs.HasDegreeArc γ D) :
    HasDegree (ofFinite γ) D := ⟨convex_Icc _ _,h⟩

def parabola (a b:ℝ) (S:Set ℝ) : Arc := ⟨S,fun t=>⟨a+b*t^2,t⟩⟩
def horizontal (y:ℝ) (S:Set ℝ) : Arc := ⟨S,fun t=>⟨t,y⟩⟩

theorem parabola_continuous (a b:ℝ) : Continuous (parabola a b Set.univ).parameter := by
  have he:(parabola a b Set.univ).parameter=fun t:ℝ=>((a+b*t^2:ℝ):ℂ)+(t:ℂ)*Complex.I := by
    funext t;apply Complex.ext <;> simp [parabola,pow_two]
  rw [he]
  fun_prop

theorem horizontal_continuous (y:ℝ) : Continuous (horizontal y Set.univ).parameter := by
  have he:(horizontal y Set.univ).parameter=fun t:ℝ=>(t:ℂ)+(y:ℂ)*Complex.I := by
    funext t;apply Complex.ext <;> simp [horizontal]
  rw [he]
  fun_prop

theorem parabola_degree (a b:ℝ) {S:Set ℝ} (hS:Convex ℝ S) : HasDegree (parabola a b S) 2 := by
  refine ⟨hS,(parabola_continuous a b).continuousOn,?_,quadratic (-a) 1 0 0 0 (-b),
    quadratic_nonzero (by simp),quadratic_degree _ _ _ _ _ _,?_⟩
  · intro t ht u hu he
    exact congrArg Complex.im he
  · intro t ht
    simp [parabola,quadratic]

theorem horizontal_degree (y:ℝ) {S:Set ℝ} (hS:Convex ℝ S) : HasDegree (horizontal y S) 2 := by
  refine ⟨hS,(horizontal_continuous y).continuousOn,?_,quadratic (-y) 0 1 0 0 0,
    quadratic_nonzero (by simp),quadratic_degree _ _ _ _ _ _,?_⟩
  · intro t ht u hu he
    exact congrArg Complex.re he
  · intro t ht
    simp [horizontal,quadratic]

def negate (a:Arc) : Arc := ⟨a.domain,fun t=>-(a.parameter t)⟩
def invert (a:Arc) : Arc := ⟨a.domain,fun t=>(a.parameter t)⁻¹⟩

/-- A named quadratic equation retains the coefficients required by exact
reciprocal homogenization; it is stronger than a mere degree witness. -/
def HasQuadratic (a:Arc) : Prop :=
  Convex ℝ a.domain ∧ ContinuousOn a.parameter a.domain ∧ InjOn a.parameter a.domain ∧
    ∃c d e f g k:ℝ, ¬(c=0∧d=0∧e=0∧f=0∧g=0∧k=0) ∧
      ∀t∈a.domain,eval ![(a.parameter t).re,(a.parameter t).im] (quadratic c d e f g k)=0

theorem quadratic_degree_arc {a:Arc} (ha:HasQuadratic a) : HasDegree a 2 := by
  obtain ⟨hs,hc,hi,c,d,e,f,g,k,hn,hz⟩:=ha
  exact ⟨hs,hc,hi,_,quadratic_nonzero hn,quadratic_degree _ _ _ _ _ _,hz⟩

theorem parabola_quadratic (a b:ℝ) {S:Set ℝ} (hS:Convex ℝ S) : HasQuadratic (parabola a b S) := by
  refine ⟨hS,(parabola_continuous a b).continuousOn,?_, -a,1,0,0,0,-b,by simp,?_⟩
  · intro t ht u hu he;exact congrArg Complex.im he
  · intro t ht;simp [parabola,quadratic]

theorem horizontal_quadratic (y:ℝ) {S:Set ℝ} (hS:Convex ℝ S) : HasQuadratic (horizontal y S) := by
  refine ⟨hS,(horizontal_continuous y).continuousOn,?_, -y,0,1,0,0,0,by simp,?_⟩
  · intro t ht u hu he;exact congrArg Complex.re he
  · intro t ht;simp [horizontal,quadratic]

theorem negate_quadratic {a:Arc} (ha:HasQuadratic a) : HasQuadratic (negate a) := by
  obtain ⟨hs,hc,hi,c,d,e,f,g,k,hn,hz⟩:=ha
  refine ⟨hs,hc.neg,?_,c,-d,-e,f,g,k,?_,?_⟩
  · intro t ht u hu he;exact hi ht hu (neg_injective he)
  · simpa using hn
  · intro t ht
    have H:=hz t ht
    simp only [quadratic,map_add,map_mul,map_pow,eval_C,eval_X,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons] at H ⊢
    simpa [negate] using H

theorem invert_degree {a:Arc} (ha:HasQuadratic a) (h0:(0:ℂ)∉trace a) : HasDegree (invert a) 4 := by
  obtain ⟨hs,hc,hi,c,d,e,f,g,k,hn,hz⟩:=ha
  have ha0:∀t∈a.domain,a.parameter t≠0 := fun t ht he=>h0 ⟨t,ht,he⟩
  refine ⟨hs,hc.inv₀ ha0,?_,reciprocal c d e f g k,reciprocal_nonzero hn,
    reciprocal_degree _ _ _ _ _ _,?_⟩
  · intro t ht u hu he;exact hi ht hu (inv_injective he)
  · intro t ht
    apply (complex_reciprocal_zero_iff _ _ _ _ _ _ (inv_ne_zero (ha0 t ht))).mpr
    simpa only [inv_inv] using hz t ht

theorem trace_negate (a:Arc) : trace (negate a) = (fun z:ℂ=>-z) '' trace a := by
  simp [trace,negate,image_image,Function.comp_def]

theorem trace_invert (a:Arc) : trace (invert a) = (fun z:ℂ=>z⁻¹) '' trace a := by
  simp [trace,invert,image_image,Function.comp_def]

end ArithmeticTopology.AlgebraicArcs
#print axioms ArithmeticTopology.AlgebraicArcs.ofFinite_degree
#print axioms ArithmeticTopology.AlgebraicArcs.parabola_degree
#print axioms ArithmeticTopology.AlgebraicArcs.horizontal_degree
#print axioms ArithmeticTopology.AlgebraicArcs.negate_quadratic
#print axioms ArithmeticTopology.AlgebraicArcs.invert_degree
