import ArithmeticTopology.BentAlgebraicArcs

noncomputable section
namespace ArithmeticTopology.SymmetricAlgebraicArcs
open Set AlgebraicArcs BentAlgebraicArcs

def outer (arcs:List Arc) : List Arc := arcs ++ arcs.map negate
def global (arcs:List Arc) : List Arc := outer arcs ++ (outer arcs).map invert

theorem outer_count (arcs:List Arc) : (outer arcs).length=2*arcs.length := by simp [outer];omega
theorem global_count (arcs:List Arc) : (global arcs).length=4*arcs.length := by simp [global,outer];omega

theorem outer_quadratic {arcs:List Arc} (hq:∀a∈arcs,HasQuadratic a) {a:Arc} (ha:a∈outer arcs) : HasQuadratic a := by
  rcases List.mem_append.mp ha with ha|ha
  · exact hq a ha
  · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    exact negate_quadratic (hq b hb)

theorem outer_degree {arcs:List Arc} (hq:∀a∈arcs,HasQuadratic a) {a:Arc} (ha:a∈outer arcs) : HasDegree a 2 :=
  quadratic_degree_arc (outer_quadratic hq ha)

theorem outer_property {arcs:List Arc} {P:ℂ→Prop} (hp:∀a∈arcs,∀z∈trace a,P z)
    (hn:∀z,P z→P (-z)) {a:Arc} (ha:a∈outer arcs) {z:ℂ} (hz:z∈trace a) : P z := by
  rcases List.mem_append.mp ha with ha|ha
  · exact hp a ha z hz
  · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    rw [trace_negate] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    exact hn w (hp b hb w hw)

theorem global_degree {arcs:List Arc} (hq:∀a∈arcs,HasQuadratic a)
    (h0:∀a∈arcs,(0:ℂ)∉trace a) {a:Arc} (ha:a∈global arcs) : HasDegree a 4 := by
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨hs,hc,hi,p,hp,hd,hz⟩:=outer_degree hq ha
    exact ⟨hs,hc,hi,p,hp,hd.trans (by norm_num),hz⟩
  · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    apply invert_degree (outer_quadratic hq hb)
    intro hz
    exact outer_property (P:=fun z:ℂ=>z≠0) (fun a ha z hz he=>h0 a ha (he ▸ hz))
      (fun _ hn=>neg_ne_zero.mpr hn) hb hz rfl

theorem global_property {arcs:List Arc} {P:ℂ→Prop} (hp:∀a∈arcs,∀z∈trace a,P z)
    (hn:∀z,P z→P (-z)) (hi:∀z,P z→P z⁻¹) {a:Arc} (ha:a∈global arcs) {z:ℂ} (hz:z∈trace a) : P z := by
  rcases List.mem_append.mp ha with ha|ha
  · exact outer_property hp hn ha hz
  · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
    rw [trace_invert] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    exact hi w (outer_property hp hn hb hw)

theorem covered_outer {arcs:List Arc} {z:ℂ} (hz:Covered arcs z) : Covered (outer arcs) z := by
  obtain ⟨a,ha,hz⟩:=hz
  exact ⟨a,List.mem_append_left _ ha,hz⟩

theorem covered_negative {arcs:List Arc} {z:ℂ} (hz:Covered arcs z) : Covered (outer arcs) (-z) := by
  obtain ⟨a,ha,hz⟩:=hz
  exact ⟨negate a,List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩),by rw [trace_negate];exact ⟨z,hz,rfl⟩⟩

theorem covered_global {arcs:List Arc} {z:ℂ} (hz:Covered (outer arcs) z) : Covered (global arcs) z := by
  obtain ⟨a,ha,hz⟩:=hz
  exact ⟨a,List.mem_append_left _ ha,hz⟩

theorem covered_inverse {arcs:List Arc} {z:ℂ} (hz:Covered (outer arcs) z) : Covered (global arcs) z⁻¹ := by
  obtain ⟨a,ha,hz⟩:=hz
  exact ⟨invert a,List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩),by rw [trace_invert];exact ⟨z,hz,rfl⟩⟩

end ArithmeticTopology.SymmetricAlgebraicArcs
#print axioms ArithmeticTopology.SymmetricAlgebraicArcs.global_degree
#print axioms ArithmeticTopology.SymmetricAlgebraicArcs.global_property
#print axioms ArithmeticTopology.SymmetricAlgebraicArcs.covered_inverse
