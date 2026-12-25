import ArithmeticTopology.BentAlgebraicArcs
import ArithmeticTopology.GraphSeparatorGeometry

noncomputable section
namespace ArithmeticTopology.GraphAlgebraicArcs
open Set AlgebraicArcs GraphSeparatorGeometry
open BentAlgebraicArcs (Covered)

def curves (a b c d H:ℝ) : List AlgebraicArcs.Arc :=
  [parabola a b (Icc (-Real.sqrt H) (Real.sqrt H)),
   parabola c d (Icc (-Real.sqrt H) (Real.sqrt H)),
   horizontal (Real.sqrt H) (Icc (a+b*H) (c+d*H)),
   horizontal (-Real.sqrt H) (Icc (a+b*H) (c+d*H))]

theorem curves_count (a b c d H:ℝ) : (curves a b c d H).length=4 := rfl

theorem curves_quadratic (a b c d H:ℝ) {arc:AlgebraicArcs.Arc} (hm:arc∈curves a b c d H) :
    HasQuadratic arc := by
  simp only [curves,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact parabola_quadratic _ _ (convex_Icc _ _)
  · exact parabola_quadratic _ _ (convex_Icc _ _)
  · exact horizontal_quadratic _ (convex_Icc _ _)
  · exact horizontal_quadratic _ (convex_Icc _ _)

theorem parabola_trace_of_sq {a b H:ℝ} (hH:0≤H) {z:ℂ}
    (hT:z.im^2≤H) (hx:z.re=a+b*z.im^2) :
    z∈trace (parabola a b (Icc (-Real.sqrt H) (Real.sqrt H))) := by
  have hs:=Real.sq_sqrt hH
  have hsn:=Real.sqrt_nonneg H
  refine ⟨z.im,⟨by nlinarith,by nlinarith⟩,?_⟩
  apply Complex.ext
  · exact hx.symm
  · rfl

theorem connector_covered {a b c d H:ℝ} (hH:0≤H) {z:ℂ}
    (hT:z.im^2=H) (hl:a+b*H≤z.re) (hr:z.re≤c+d*H) : Covered (curves a b c d H) z := by
  have hs:z.im^2=(Real.sqrt H)^2 := hT.trans (Real.sq_sqrt hH).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hn
  · refine ⟨horizontal (Real.sqrt H) (Icc (a+b*H) (c+d*H)),by simp [curves],z.re,⟨hl,hr⟩,?_⟩
    apply Complex.ext
    · rfl
    · exact hp.symm
  · refine ⟨horizontal (-Real.sqrt H) (Icc (a+b*H) (c+d*H)),by simp [curves],z.re,⟨hl,hr⟩,?_⟩
    apply Complex.ext
    · rfl
    · exact hn.symm

theorem frontier_covered {a b c d H:ℝ} (hH:0<H) (hw:a+b*H<c+d*H)
    {z:ℂ} (hz:z∈frontier (region (fun t=>a+b*t) (fun t=>c+d*t) H)) : Covered (curves a b c d H) z := by
  have hA:Continuous (fun t:ℝ=>a+b*t) := by fun_prop
  have hB:Continuous (fun t:ℝ=>c+d*t) := by fun_prop
  obtain ⟨t,ht,hl|hm|hr⟩:=frontier_three_graphs hA hB hH hw hz
  · refine ⟨parabola a b (Icc (-Real.sqrt H) (Real.sqrt H)),by simp [curves],?_⟩
    exact parabola_trace_of_sq hH.le (by nlinarith [ht.1,ht.2]) (by rw [hl.2];exact hl.1)
  · apply connector_covered hH.le hm.2
    · have he:=hm.1
      change z.re=(1-t)*(a+b*H)+t*(c+d*H) at he
      nlinarith [ht.1,ht.2]
    · have he:=hm.1
      change z.re=(1-t)*(a+b*H)+t*(c+d*H) at he
      nlinarith [ht.1,ht.2]
  · refine ⟨parabola c d (Icc (-Real.sqrt H) (Real.sqrt H)),by simp [curves],?_⟩
    exact parabola_trace_of_sq hH.le (by nlinarith [ht.1,ht.2]) (by rw [hr.2];exact hr.1)

theorem curves_excluded {a b c d H:ℝ} (hH:0≤H) {S:Set ℂ}
    (hl:∀z:ℂ,z.im^2≤H → z.re=a+b*z.im^2 → z∉S)
    (hr:∀z:ℂ,z.im^2≤H → z.re=c+d*z.im^2 → z∉S)
    (hm:∀z:ℂ,z.im^2=H → a+b*H≤z.re → z.re≤c+d*H → z∉S)
    {arc:AlgebraicArcs.Arc} (ha:arc∈curves a b c d H) {z:ℂ} (hz:z∈trace arc) : z∉S := by
  have hs:=Real.sq_sqrt hH
  have hsn:=Real.sqrt_nonneg H
  simp only [curves,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · obtain ⟨t,ht,rfl⟩:=hz
    apply hl
    · change t^2≤H;obtain ⟨ht0,ht1⟩:=ht;nlinarith
    · rfl
  · obtain ⟨t,ht,rfl⟩:=hz
    apply hr
    · change t^2≤H;obtain ⟨ht0,ht1⟩:=ht;nlinarith
    · rfl
  · obtain ⟨t,ht,rfl⟩:=hz
    exact hm _ hs ht.1 ht.2
  · obtain ⟨t,ht,rfl⟩:=hz
    apply hm
    · change (-Real.sqrt H)^2=H;nlinarith
    · exact ht.1
    · exact ht.2

end ArithmeticTopology.GraphAlgebraicArcs
#print axioms ArithmeticTopology.GraphAlgebraicArcs.curves_count
#print axioms ArithmeticTopology.GraphAlgebraicArcs.curves_quadratic
#print axioms ArithmeticTopology.GraphAlgebraicArcs.frontier_covered
#print axioms ArithmeticTopology.GraphAlgebraicArcs.curves_excluded
