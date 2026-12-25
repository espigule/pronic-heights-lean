import ArithmeticTopology.VerticalShapeArcs
import ArithmeticTopology.UpperVerticalSeparator
import ArithmeticTopology.RealizedShapeFamilies

noncomputable section
namespace ArithmeticTopology.VerticalBlockComponents
open Set BarrierFamilies UniformVerticalSeparator RealizedShapeFamilies AntennaDeformation

theorem three_of_family {h:ℕ} (hh:1≤h) {E G:ℕ} {extra:ℂ→Prop}
    (H:ShapeBarrierFamilies.HasBarrierFamily (h:ℤ) E G extra) :
    ∃p:Fin 3→ℂ,(∀i,p i∈exteriorCore (h:ℤ)) ∧
      Function.Injective (fun i=>connectedComponentIn (exteriorCore (h:ℤ)) (p i)) := by
  obtain ⟨u,outer,whole,hF,hshape,hP,_⟩:=realize_family hh H
  exact FiveClopenPieces.components_of_nonempty_clopen_pieces hP.1 hP.2.1

theorem lower_components {h:ℕ} {q:ℤ} (hq:5≤q)
    (hl:q*(q-1)+1≤(h:ℤ)) (hu:(h:ℤ)≤q^2-3) :
    ∃p:Fin 3→ℂ,(∀i,p i∈exteriorCore (h:ℤ)) ∧
      Function.Injective (fun i=>connectedComponentIn (exteriorCore (h:ℤ)) (p i)) := by
  have hh:1≤h:=by
    have hhi:(1:ℤ)≤h:=by nlinarith
    exact_mod_cast hhi
  exact three_of_family hh (VerticalShapeArcs.vertical_family h q hq hl hu)

theorem upper_components {h:ℕ} {q:ℤ} (hq:5≤q)
    (hl:q^2+1≤(h:ℤ)) (hu:(h:ℤ)≤q^2+q-3) :
    ∃p:Fin 3→ℂ,(∀i,p i∈exteriorCore (h:ℤ)) ∧
      Function.Injective (fun i=>connectedComponentIn (exteriorCore (h:ℤ)) (p i)) := by
  have hq3:3≤q:=by omega
  have hqr:(3:ℝ)≤q:=by exact_mod_cast hq3
  have ha:(3:ℝ)≤(q:ℝ)+1/2:=by linarith
  have hh:1≤h:=by
    have hhi:(1:ℤ)≤h:=by nlinarith
    exact_mod_cast hhi
  apply three_of_family hh
  apply RightShapeArcs.to_family (extra:=fun _=>True) (fun _ _=>trivial) (fun _ _=>trivial) (k:=1)
  apply VerticalShapeArcs.of_line (cut_gt_one ha)
    (fun z hz=>⟨UpperVerticalSeparator.upper_cut_not_mem_core hh hq hu hz,trivial⟩)
    (UpperVerticalSeparator.witness_mem_core hq3 hl)
  change cut ((q:ℝ)+1/2)<(q:ℝ)+1
  convert cut_lt_add_half ha using 1
  ring

/-- Both literal manuscript intervals, written in coefficient height h=n−1. -/
theorem vertical_blocks {h:ℕ} {q:ℤ} (hq:5≤q)
    (hr:(q*(q-1)+1≤(h:ℤ) ∧ (h:ℤ)≤q^2-3) ∨
      (q^2+1≤(h:ℤ) ∧ (h:ℤ)≤q^2+q-3)) :
    ∃p:Fin 3→ℂ,(∀i,p i∈exteriorCore (h:ℤ)) ∧
      Function.Injective (fun i=>connectedComponentIn (exteriorCore (h:ℤ)) (p i)) := by
  rcases hr with hr|hr
  · exact lower_components hq hr.1 hr.2
  · exact upper_components hq hr.1 hr.2

end ArithmeticTopology.VerticalBlockComponents
#print axioms ArithmeticTopology.VerticalBlockComponents.vertical_blocks
