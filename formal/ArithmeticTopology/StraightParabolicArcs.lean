import ArithmeticTopology.GraphAlgebraicArcs
import ArithmeticTopology.SymmetricAlgebraicArcs

noncomputable section
namespace ArithmeticTopology.StraightParabolicArcs
open Set AlgebraicArcs

/-- The entire trace lies on a vertical parabola (including a vertical line)
or a horizontal line. This explicitly retains the exterior geometry. -/
def HasShape (arc:Arc) : Prop :=
  (∃a b:ℝ,∀z∈trace arc,z.re=a+b*z.im^2) ∨
  (∃a:ℝ,∀z∈trace arc,z.im=a)

theorem parabola_shape (a b:ℝ) (S:Set ℝ) : HasShape (parabola a b S) := by
  left
  refine ⟨a,b,?_⟩
  rintro z ⟨t,ht,rfl⟩
  rfl

theorem horizontal_shape (a:ℝ) (S:Set ℝ) : HasShape (horizontal a S) := by
  right
  refine ⟨a,?_⟩
  rintro z ⟨t,ht,rfl⟩
  rfl

theorem negate_shape {arc:Arc} (hs:HasShape arc) : HasShape (negate arc) := by
  rcases hs with ⟨a,b,hp⟩|⟨a,hp⟩
  · left
    refine ⟨-a,-b,?_⟩
    rintro z ⟨t,ht,rfl⟩
    have H:=hp _ ⟨t,ht,rfl⟩
    change -(arc.parameter t).re= -a+ -b*(-(arc.parameter t).im)^2
    rw [H]
    ring
  · right
    refine ⟨-a,?_⟩
    rintro z ⟨t,ht,rfl⟩
    exact congrArg Neg.neg (hp _ ⟨t,ht,rfl⟩)

def conjugate (arc:Arc) : Arc := ⟨arc.domain,fun t=>star (arc.parameter t)⟩

theorem conjugate_shape {arc:Arc} (hs:HasShape arc) : HasShape (conjugate arc) := by
  rcases hs with ⟨a,b,hp⟩|⟨a,hp⟩
  · left
    refine ⟨a,b,?_⟩
    rintro z ⟨t,ht,rfl⟩
    simpa [conjugate] using hp _ ⟨t,ht,rfl⟩
  · right
    refine ⟨-a,?_⟩
    rintro z ⟨t,ht,rfl⟩
    exact congrArg Neg.neg (hp _ ⟨t,ht,rfl⟩)

theorem bent_shapes (a b c d T:ℝ) {arc:Arc} (hm:arc∈BentAlgebraicArcs.curves a b c d T) :
    HasShape arc := by
  simp only [BentAlgebraicArcs.curves,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact parabola_shape _ _ _
  · exact horizontal_shape _ _
  · exact horizontal_shape _ _
  · exact parabola_shape _ _ _
  · exact parabola_shape _ _ _

theorem graph_shapes (a b c d T:ℝ) {arc:Arc} (hm:arc∈GraphAlgebraicArcs.curves a b c d T) :
    HasShape arc := by
  simp only [GraphAlgebraicArcs.curves,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact parabola_shape _ _ _
  · exact parabola_shape _ _ _
  · exact horizontal_shape _ _
  · exact horizontal_shape _ _

theorem outer_shape {arcs:List Arc} (hs:∀a∈arcs,HasShape a)
    {a:Arc} (ha:a∈SymmetricAlgebraicArcs.outer arcs) : HasShape a := by
  rcases List.mem_append.mp ha with ha|ha
  · exact hs a ha
  · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact negate_shape (hs b hb)

open BoundedEscapeChecker FiniteArcAlgebra SymmetricFiniteArcs

theorem finite_upper_shape {a:BoundedEscapeChecker.Arc} (ha:Valid a) : HasShape (ofFinite (upperParam a)) := by
  by_cases hT:a.T0=a.T1
  · right
    refine ⟨Real.sqrt (a.T0:ℝ),?_⟩
    rintro z ⟨t,ht,rfl⟩
    change Real.sqrt (arcT a t)=Real.sqrt (a.T0:ℝ)
    congr 1
    simp only [arcT,←hT]
    ring
  · left
    have hd:(a.T1:ℝ)-(a.T0:ℝ)≠0:=by exact_mod_cast sub_ne_zero.mpr (Ne.symm hT)
    refine ⟨(a.x0:ℝ)-((a.x1:ℝ)-a.x0)*a.T0/((a.T1:ℝ)-a.T0),
      ((a.x1:ℝ)-a.x0)/((a.T1:ℝ)-a.T0),?_⟩
    rintro z ⟨t,ht,rfl⟩
    change arcX a t=_+_* (upperParam a t).im^2
    rw [(upperParam_coordinates ha ht).2]
    dsimp [arcX,arcT]
    field_simp
    ring

theorem finite_reflected_shape {a:BoundedEscapeChecker.Arc} (ha:Valid a) (i:Fin 4) :
    HasShape (ofFinite (fun t=>reflect i (upperParam a t))) := by
  have H:=finite_upper_shape ha
  fin_cases i
  · simpa only [reflect,Matrix.cons_val_zero] using H
  · simpa only [reflect,Matrix.cons_val_one,Matrix.head_cons] using conjugate_shape H
  · simpa only [reflect,Matrix.cons_val_two,Matrix.head_cons] using negate_shape H
  · simpa only [reflect,Matrix.cons_val_three,Matrix.head_cons] using negate_shape (conjugate_shape H)

theorem finite_exterior_shape {arcs:List BoundedEscapeChecker.Arc} (ha:∀a∈arcs,Valid a)
    {γ:ℝ→ℂ} (hγ:γ∈exteriorCurves arcs) : HasShape (ofFinite γ) := by
  obtain ⟨a,ha',hmem⟩:=List.mem_flatMap.mp hγ
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp hmem
  exact finite_reflected_shape (ha a ha') i

end ArithmeticTopology.StraightParabolicArcs
#print axioms ArithmeticTopology.StraightParabolicArcs.finite_exterior_shape
