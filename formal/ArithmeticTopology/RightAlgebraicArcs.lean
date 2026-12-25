import ArithmeticTopology.GraphAlgebraicArcs
import ArithmeticTopology.SymmetricAlgebraicArcs
import ArithmeticTopology.RightCoreSeparator

noncomputable section
namespace ArithmeticTopology.RightAlgebraicArcs
open Set AlgebraicArcs BentAlgebraicArcs

def HasRightArcs (h:ℤ) (k:ℕ) : Prop :=
  ∃arcs:List Arc,arcs.length≤k ∧ (∀a∈arcs,HasQuadratic a) ∧
    (∀a∈arcs,∀z∈trace a,z∉coreClosure h) ∧ (∀a∈arcs,(0:ℂ)∉trace a) ∧
    ∃u:Set ℂ,IsOpen u ∧ u⊆{z:ℂ|1<z.re} ∧
      (∃w,w∈coreClosure h ∧ w∈u) ∧ ∀z∈frontier u,Covered arcs z

theorem of_bent {h:ℤ} {A B:ℝ→ℝ} {a b c d T:ℝ}
    (hA:∀t,A t=a+b*t) (hB:∀t,B t=c+d*t) (hT:0≤T)
    (ho:∀t∈Icc (0:ℝ) T,A t≤B t)
    (hl:∀z:ℂ,z.im^2≤T → z.re=A (z.im^2) → z∉coreClosure h)
    (hm:∀z:ℂ,z.im^2=T → A T≤z.re → z.re≤B T → z∉coreClosure h)
    (hr:∀z:ℂ,T≤z.im^2 → z.re=B (z.im^2) → z∉coreClosure h)
    (hzero:A 0≠0) (hTpos:0<T)
    {w:ℂ} (hw:w∈coreClosure h) (hwu:w∈BentGraphSeparatorGeometry.region A B T)
    (hu:BentGraphSeparatorGeometry.region A B T⊆{z:ℂ|1<z.re}) : HasRightArcs h 5 := by
  have hAe:A=fun t=>a+b*t := funext hA
  have hBe:B=fun t=>c+d*t := funext hB
  subst A;subst B
  refine ⟨BentAlgebraicArcs.curves a b c d T,by simp [BentAlgebraicArcs.curves_count],
    fun _ ha=>curves_quadratic _ _ _ _ _ ha,?_,?_,
    BentGraphSeparatorGeometry.region (fun t=>a+b*t) (fun t=>c+d*t) T,
    BentGraphSeparatorGeometry.region_isOpen (by fun_prop) (by fun_prop) T,hu,⟨w,hw,hwu⟩,?_⟩
  · exact fun _ ha _ hz=>curves_excluded hT hl hm hr ha hz
  · intro arc ha hz
    have H:=curves_excluded (S:={0}) hT (fun z _ hx hz=>by subst z;simp at hx;exact hzero (by simpa using hx.symm))
      (fun z ht _ _ hz=>by subst z;norm_num at ht;linarith)
      (fun z ht _ hz=>by subst z;norm_num at ht;linarith) ha hz
    exact H (by simp)
  · exact fun _ hz=>frontier_covered hT ho hz

theorem of_graph {h:ℤ} {A B:ℝ→ℝ} {a b c d T:ℝ}
    (hA:∀t,A t=a+b*t) (hB:∀t,B t=c+d*t) (hT:0<T) (ho:A T<B T)
    (hl:∀z:ℂ,z.im^2≤T → z.re=A (z.im^2) → z∉coreClosure h)
    (hr:∀z:ℂ,z.im^2≤T → z.re=B (z.im^2) → z∉coreClosure h)
    (hm:∀z:ℂ,z.im^2=T → A T≤z.re → z.re≤B T → z∉coreClosure h)
    (hAzero:A 0≠0) (hBzero:B 0≠0)
    {w:ℂ} (hw:w∈coreClosure h) (hwu:w∈GraphSeparatorGeometry.region A B T)
    (hu:GraphSeparatorGeometry.region A B T⊆{z:ℂ|1<z.re}) : HasRightArcs h 4 := by
  have hAe:A=fun t=>a+b*t := funext hA
  have hBe:B=fun t=>c+d*t := funext hB
  subst A;subst B
  refine ⟨GraphAlgebraicArcs.curves a b c d T,by simp [GraphAlgebraicArcs.curves_count],
    fun _ ha=>GraphAlgebraicArcs.curves_quadratic _ _ _ _ _ ha,?_,?_,
    GraphSeparatorGeometry.region (fun t=>a+b*t) (fun t=>c+d*t) T,
    GraphSeparatorGeometry.region_isOpen (by fun_prop) (by fun_prop) T,hu,⟨w,hw,hwu⟩,?_⟩
  · exact fun _ ha _ hz=>GraphAlgebraicArcs.curves_excluded hT.le hl hr hm ha hz
  · intro arc ha hz
    have H:=GraphAlgebraicArcs.curves_excluded (S:={0}) hT.le
      (fun z _ hx hz=>by subst z;simp at hx;exact hAzero (by simpa using hx.symm))
      (fun z _ hx hz=>by subst z;simp at hx;exact hBzero (by simpa using hx.symm))
      (fun z ht _ _ hz=>by subst z;norm_num at ht;linarith) ha hz
    exact H (by simp)
  · exact fun _ hz=>GraphAlgebraicArcs.frontier_covered hT ho hz

end ArithmeticTopology.RightAlgebraicArcs
#print axioms ArithmeticTopology.RightAlgebraicArcs.of_bent
#print axioms ArithmeticTopology.RightAlgebraicArcs.of_graph
