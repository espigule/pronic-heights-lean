import ArithmeticTopology.AlgebraicArcs
import ArithmeticTopology.BentGraphSeparatorGeometry

noncomputable section
namespace ArithmeticTopology.BentAlgebraicArcs
open Set AlgebraicArcs BentGraphSeparatorGeometry

def curves (a b c d T:ℝ) : List AlgebraicArcs.Arc :=
  [parabola a b (Icc (-Real.sqrt T) (Real.sqrt T)),
   horizontal (Real.sqrt T) (Icc (a+b*T) (c+d*T)),
   horizontal (-Real.sqrt T) (Icc (a+b*T) (c+d*T)),
   parabola c d (Ici (Real.sqrt T)),
   parabola c d (Iic (-Real.sqrt T))]

def Covered (arcs:List AlgebraicArcs.Arc) (z:ℂ) : Prop := ∃arc∈arcs,z∈trace arc

theorem curves_count (a b c d T:ℝ) : (curves a b c d T).length=5 := rfl

theorem curves_quadratic (a b c d T:ℝ) {arc:AlgebraicArcs.Arc} (hm:arc∈curves a b c d T) :
    HasQuadratic arc := by
  simp only [curves,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl
  · exact parabola_quadratic _ _ (convex_Icc _ _)
  · exact horizontal_quadratic _ (convex_Icc _ _)
  · exact horizontal_quadratic _ (convex_Icc _ _)
  · exact parabola_quadratic _ _ (convex_Ici _)
  · exact parabola_quadratic _ _ (convex_Iic _)

theorem covered_lower {a b c d T:ℝ} (hT:0≤T) {z:ℂ}
    (ht:z.im^2≤T) (hx:z.re=a+b*z.im^2) : Covered (curves a b c d T) z := by
  have hs:=Real.sq_sqrt hT
  have hsn:=Real.sqrt_nonneg T
  have hz:z.im∈Icc (-Real.sqrt T) (Real.sqrt T) := by
    constructor <;> nlinarith
  refine ⟨parabola a b (Icc (-Real.sqrt T) (Real.sqrt T)),by simp [curves],z.im,hz,?_⟩
  apply Complex.ext
  · exact hx.symm
  · rfl

theorem covered_connector {a b c d T:ℝ} (hT:0≤T) {z:ℂ}
    (ht:z.im^2=T) (hl:a+b*T≤z.re) (hr:z.re≤c+d*T) : Covered (curves a b c d T) z := by
  have hs: z.im^2=(Real.sqrt T)^2 := ht.trans (Real.sq_sqrt hT).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp|hn
  · refine ⟨horizontal (Real.sqrt T) (Icc (a+b*T) (c+d*T)),by simp [curves],z.re,⟨hl,hr⟩,?_⟩
    apply Complex.ext
    · rfl
    · exact hp.symm
  · refine ⟨horizontal (-Real.sqrt T) (Icc (a+b*T) (c+d*T)),by simp [curves],z.re,⟨hl,hr⟩,?_⟩
    apply Complex.ext
    · rfl
    · exact hn.symm

theorem covered_upper {a b c d T:ℝ} (hT:0≤T) {z:ℂ}
    (ht:T≤z.im^2) (hx:z.re=c+d*z.im^2) : Covered (curves a b c d T) z := by
  have hs:=Real.sq_sqrt hT
  have hsn:=Real.sqrt_nonneg T
  by_cases hp:0≤z.im
  · have hz:z.im∈Ici (Real.sqrt T) := by change Real.sqrt T≤z.im;nlinarith
    refine ⟨parabola c d (Ici (Real.sqrt T)),by simp [curves],z.im,hz,?_⟩
    apply Complex.ext
    · exact hx.symm
    · rfl
  · have hz:z.im∈Iic (-Real.sqrt T) := by change z.im≤-Real.sqrt T;nlinarith [le_of_not_ge hp]
    refine ⟨parabola c d (Iic (-Real.sqrt T)),by simp [curves],z.im,hz,?_⟩
    apply Complex.ext
    · exact hx.symm
    · rfl

theorem frontier_covered {a b c d T:ℝ} (hT:0≤T)
    (ho:∀t∈Icc (0:ℝ) T,a+b*t≤c+d*t) {z:ℂ}
    (hz:z∈frontier (region (fun t=>a+b*t) (fun t=>c+d*t) T)) : Covered (curves a b c d T) z := by
  have hA:Continuous (fun t:ℝ=>a+b*t) := by fun_prop
  have hB:Continuous (fun t:ℝ=>c+d*t) := by fun_prop
  rcases frontier_three_parts hA hB ho hz with hl|hm|hr
  · exact covered_lower hT hl.1 hl.2
  · exact covered_connector hT hm.1 hm.2.1 hm.2.2
  · exact covered_upper hT hr.1 hr.2

theorem curves_excluded {a b c d T:ℝ} (hT:0≤T) {S:Set ℂ}
    (hl:∀z:ℂ,z.im^2≤T → z.re=a+b*z.im^2 → z∉S)
    (hm:∀z:ℂ,z.im^2=T → a+b*T≤z.re → z.re≤c+d*T → z∉S)
    (hr:∀z:ℂ,T≤z.im^2 → z.re=c+d*z.im^2 → z∉S)
    {arc:AlgebraicArcs.Arc} (ha:arc∈curves a b c d T) {z:ℂ} (hz:z∈trace arc) : z∉S := by
  have hs:=Real.sq_sqrt hT
  have hsn:=Real.sqrt_nonneg T
  simp only [curves,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨t,ht,rfl⟩:=hz
    apply hl
    · change t^2≤T
      obtain ⟨ht0,ht1⟩:=ht
      nlinarith
    · rfl
  · obtain ⟨t,ht,rfl⟩:=hz
    exact hm _ hs ht.1 ht.2
  · obtain ⟨t,ht,rfl⟩:=hz
    apply hm
    · change (-Real.sqrt T)^2=T;nlinarith
    · exact ht.1
    · exact ht.2
  · obtain ⟨t,ht,rfl⟩:=hz
    apply hr
    · change T≤t^2
      change Real.sqrt T≤t at ht
      nlinarith
    · rfl
  · obtain ⟨t,ht,rfl⟩:=hz
    apply hr
    · change T≤t^2
      change t≤-Real.sqrt T at ht
      nlinarith
    · rfl

end ArithmeticTopology.BentAlgebraicArcs
#print axioms ArithmeticTopology.BentAlgebraicArcs.curves_count
#print axioms ArithmeticTopology.BentAlgebraicArcs.curves_quadratic
#print axioms ArithmeticTopology.BentAlgebraicArcs.frontier_covered
#print axioms ArithmeticTopology.BentAlgebraicArcs.curves_excluded
