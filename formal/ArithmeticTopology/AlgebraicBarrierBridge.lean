import ArithmeticTopology.RightAlgebraicArcs
import ArithmeticTopology.BarrierFamilies

noncomputable section
namespace ArithmeticTopology.AlgebraicBarrierBridge
open Set AlgebraicArcs RightAlgebraicArcs SymmetricAlgebraicArcs

theorem of_right_arcs {h:ℤ} {k:ℕ} (hh:HasRightArcs h k) :
    BarrierFamilies.HasBarrierFamily h (2*k) (4*k) (fun _=>True) := by
  obtain ⟨arcs,hk,hq,hx,h0,u,hu,hr,hw,hc⟩:=hh
  have hex:∀a∈arcs,∀z∈trace a,z∉coreClosure h ∧ True := fun a ha z hz=>⟨hx a ha z hz,trivial⟩
  have hn:∀z:ℂ,(z∉coreClosure h ∧ True)→(-z∉coreClosure h ∧ True):=by
    intro z hz
    exact ⟨fun H=>hz.1 (by simpa only [RootSymmetry.core_neg_iff] using H),trivial⟩
  have hi:∀z:ℂ,(z∉coreClosure h ∧ True)→(z⁻¹∉coreClosure h ∧ True):=by
    intro z hz
    exact ⟨fun H=>hz.1 ((coreClosure_inv_iff h z).mp H),trivial⟩
  refine ⟨u,hu,?_,hr,hw,outer arcs,global arcs,?_,?_,
    fun _ ha=>outer_degree hq ha,fun _ ha=>global_degree hq h0 ha,
    fun _ ha _ hz=>outer_property hex hn ha hz,fun _ ha _ hz=>global_property hex hn hi ha hz,?_⟩
  · apply Set.disjoint_left.mpr
    intro z hz
    obtain ⟨a,ha,hza⟩:=hc z hz
    exact hx a ha z hza
  · rw [outer_count];omega
  · rw [global_count];omega
  · intro z hz
    have H:=hc z hz
    have H1:=covered_outer H
    have H2:=covered_negative H
    refine ⟨H1,H2,covered_global H1,covered_global H2,covered_inverse H1,?_⟩
    simpa only [inv_neg] using covered_inverse H2

end ArithmeticTopology.AlgebraicBarrierBridge
#print axioms ArithmeticTopology.AlgebraicBarrierBridge.of_right_arcs
