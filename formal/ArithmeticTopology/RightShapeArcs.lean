import ArithmeticTopology.ShapeBarrierFamilies
import ArithmeticTopology.GraphAlgebraicArcs
import ArithmeticTopology.SymmetricAlgebraicArcs
import ArithmeticTopology.RightCoreSeparator

noncomputable section
namespace ArithmeticTopology.RightShapeArcs
open StraightParabolicArcs
open Set AlgebraicArcs BentAlgebraicArcs

def HasRightArcsWith (h:ℤ) (k:ℕ) (extra:ℂ→Prop) : Prop :=
  ∃arcs:List Arc,arcs.length≤k ∧ (∀a∈arcs,HasQuadratic a ∧ HasShape a) ∧
    (∀a∈arcs,∀z∈trace a,z∉coreClosure h ∧ extra z) ∧ (∀a∈arcs,(0:ℂ)∉trace a) ∧
    ∃u:Set ℂ,IsOpen u ∧ u⊆{z:ℂ|1<z.re} ∧
      (∃w,w∈coreClosure h ∧ w∈u) ∧ ∀z∈frontier u,Covered arcs z

theorem of_bent {extra:ℂ→Prop} {h:ℤ} {A B:ℝ→ℝ} {a b c d T:ℝ}
    (hA:∀t,A t=a+b*t) (hB:∀t,B t=c+d*t) (hT:0≤T)
    (ho:∀t∈Icc (0:ℝ) T,A t≤B t)
    (hl:∀z:ℂ,z.im^2≤T → z.re=A (z.im^2) → z∉coreClosure h ∧ extra z)
    (hm:∀z:ℂ,z.im^2=T → A T≤z.re → z.re≤B T → z∉coreClosure h ∧ extra z)
    (hr:∀z:ℂ,T≤z.im^2 → z.re=B (z.im^2) → z∉coreClosure h ∧ extra z)
    (hzero:A 0≠0) (hTpos:0<T)
    {w:ℂ} (hw:w∈coreClosure h) (hwu:w∈BentGraphSeparatorGeometry.region A B T)
    (hu:BentGraphSeparatorGeometry.region A B T⊆{z:ℂ|1<z.re}) : HasRightArcsWith h 5 extra := by
  have hAe:A=fun t=>a+b*t := funext hA
  have hBe:B=fun t=>c+d*t := funext hB
  subst A;subst B
  refine ⟨BentAlgebraicArcs.curves a b c d T,by simp [BentAlgebraicArcs.curves_count],
    fun _ ha=>⟨curves_quadratic _ _ _ _ _ ha,bent_shapes _ _ _ _ _ ha⟩,?_,?_,
    BentGraphSeparatorGeometry.region (fun t=>a+b*t) (fun t=>c+d*t) T,
    BentGraphSeparatorGeometry.region_isOpen (by fun_prop) (by fun_prop) T,hu,⟨w,hw,hwu⟩,?_⟩
  · intro arc ha z hz
    by_contra H
    exact curves_excluded (S:={w:ℂ|¬(w∉coreClosure h ∧ extra w)}) hT
      (fun z ht hx hn=>hn (hl z ht hx))
      (fun z ht hx hy hn=>hn (hm z ht hx hy))
      (fun z ht hx hn=>hn (hr z ht hx)) ha hz H
  · intro arc ha hz
    have H:=curves_excluded (S:={0}) hT (fun z _ hx hz=>by subst z;simp at hx;exact hzero (by simpa using hx.symm))
      (fun z ht _ _ hz=>by subst z;norm_num at ht;linarith)
      (fun z ht _ hz=>by subst z;norm_num at ht;linarith) ha hz
    exact H (by simp)
  · exact fun _ hz=>frontier_covered hT ho hz

theorem of_graph {extra:ℂ→Prop} {h:ℤ} {A B:ℝ→ℝ} {a b c d T:ℝ}
    (hA:∀t,A t=a+b*t) (hB:∀t,B t=c+d*t) (hT:0<T) (ho:A T<B T)
    (hl:∀z:ℂ,z.im^2≤T → z.re=A (z.im^2) → z∉coreClosure h ∧ extra z)
    (hr:∀z:ℂ,z.im^2≤T → z.re=B (z.im^2) → z∉coreClosure h ∧ extra z)
    (hm:∀z:ℂ,z.im^2=T → A T≤z.re → z.re≤B T → z∉coreClosure h ∧ extra z)
    (hAzero:A 0≠0) (hBzero:B 0≠0)
    {w:ℂ} (hw:w∈coreClosure h) (hwu:w∈GraphSeparatorGeometry.region A B T)
    (hu:GraphSeparatorGeometry.region A B T⊆{z:ℂ|1<z.re}) : HasRightArcsWith h 4 extra := by
  have hAe:A=fun t=>a+b*t := funext hA
  have hBe:B=fun t=>c+d*t := funext hB
  subst A;subst B
  refine ⟨GraphAlgebraicArcs.curves a b c d T,by simp [GraphAlgebraicArcs.curves_count],
    fun _ ha=>⟨GraphAlgebraicArcs.curves_quadratic _ _ _ _ _ ha,graph_shapes _ _ _ _ _ ha⟩,?_,?_,
    GraphSeparatorGeometry.region (fun t=>a+b*t) (fun t=>c+d*t) T,
    GraphSeparatorGeometry.region_isOpen (by fun_prop) (by fun_prop) T,hu,⟨w,hw,hwu⟩,?_⟩
  · intro arc ha z hz
    by_contra H
    exact GraphAlgebraicArcs.curves_excluded (S:={w:ℂ|¬(w∉coreClosure h ∧ extra w)}) hT.le
      (fun z ht hx hn=>hn (hl z ht hx))
      (fun z ht hx hn=>hn (hr z ht hx))
      (fun z ht hx hy hn=>hn (hm z ht hx hy)) ha hz H
  · intro arc ha hz
    have H:=GraphAlgebraicArcs.curves_excluded (S:={0}) hT.le
      (fun z _ hx hz=>by subst z;simp at hx;exact hAzero (by simpa using hx.symm))
      (fun z _ hx hz=>by subst z;simp at hx;exact hBzero (by simpa using hx.symm))
      (fun z ht _ _ hz=>by subst z;norm_num at ht;linarith) ha hz
    exact H (by simp)
  · exact fun _ hz=>GraphAlgebraicArcs.frontier_covered hT ho hz

open SymmetricAlgebraicArcs

theorem to_family {extra:ℂ→Prop} {h:ℤ} {k:ℕ}
    (hne:∀z,extra z→extra (-z)) (hie:∀z,extra z→extra z⁻¹)
    (hh:HasRightArcsWith h k extra) :
    ShapeBarrierFamilies.HasBarrierFamily h (2*k) (4*k) extra := by
  obtain ⟨arcs,hk,hq,hx,h0,u,hu,hr,hw,hc⟩:=hh
  have hex:∀a∈arcs,∀z∈trace a,z∉coreClosure h ∧ extra z := hx
  have hn:∀z:ℂ,(z∉coreClosure h ∧ extra z)→(-z∉coreClosure h ∧ extra (-z)):=by
    intro z hz
    exact ⟨fun H=>hz.1 (by simpa only [RootSymmetry.core_neg_iff] using H),hne z hz.2⟩
  have hi:∀z:ℂ,(z∉coreClosure h ∧ extra z)→(z⁻¹∉coreClosure h ∧ extra z⁻¹):=by
    intro z hz
    exact ⟨fun H=>hz.1 ((coreClosure_inv_iff h z).mp H),hie z hz.2⟩
  refine ⟨u,hu,?_,hr,hw,outer arcs,global arcs,?_,?_,
    fun _ ha=>⟨outer_degree (fun a ha=>(hq a ha).1) ha,outer_shape (fun a ha=>(hq a ha).2) ha⟩,fun _ ha=>global_degree (fun a ha=>(hq a ha).1) h0 ha,
    fun _ ha _ hz=>outer_property hex hn ha hz,fun _ ha _ hz=>global_property hex hn hi ha hz,?_⟩
  · apply Set.disjoint_left.mpr
    intro z hz
    obtain ⟨a,ha,hza⟩:=hc z hz
    exact (hx a ha z hza).1
  · rw [outer_count];omega
  · rw [global_count];omega
  · intro z hz
    have H:=hc z hz
    have H1:=covered_outer H
    have H2:=covered_negative H
    refine ⟨H1,H2,covered_global H1,covered_global H2,covered_inverse H1,?_⟩
    simpa only [inv_neg] using covered_inverse H2


end ArithmeticTopology.RightShapeArcs
#print axioms ArithmeticTopology.RightShapeArcs.to_family
