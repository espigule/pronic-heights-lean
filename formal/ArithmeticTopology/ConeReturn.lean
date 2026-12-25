import ArithmeticTopology.ConeCover

/-! Actual short-word returns from the whole compact paired cone. -/
noncomputable section
namespace ArithmeticTopology.ConeReturn
open CentralWords TerminalRenewal TerminalWedge TerminalBounds ConeWords ConeCover

/-- The compact cone has a legal nonempty return word, with every intermediate
state bounded by 906 and with the certificate's exact terminal margin. -/
theorem compact_cone_bounded_return {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 1/28 ≤ u) (hw : 0 ≤ w) (hwu : w ≤ u) (hs : u+w ≤ 1/3) :
    ∃ b : Bool, ∃ ds : List ℤ, Admissible ds ∧ 1 ≤ ds.length ∧ ds.length ≤ 3 ∧
      InvariantOrbits.BoundedReturn (fun d s => step x s d)
        (bounded 906) (rectangle x) ds (source x b u w) ∧
      marginRectangle x (run x (source x b u w) ds) := by
  obtain ⟨b,ds,hd,hn,hn3,hm⟩ := compact_cone_return hl hr hu hw hwu hs
  have hb := cone_states_bounded hl hr hu hw hwu hs
  have hsource : bounded 3 (source x b u w) := by
    cases b
    · exact hb.1
    · exact hb.2
  have hmargin : 0 ≤ margin x := by unfold margin; linarith
  have hrect : rectangle x (run x (source x b u w) ds) := by
    obtain ⟨hp,hv⟩ := hm
    constructor <;> linarith
  refine ⟨b,ds,hd,hn,hn3,?_,hm⟩
  apply bounded_return_of_prefix x _ ds
  · exact fun k => short_prefix_bound (by linarith) hr _ hsource ds hd hn3 k
  · exact hrect

/-- Below the endpoint parameter, the same concrete cone words land strictly
inside the moving rectangle. This does not assert that every rectangle state
has a strict return. -/
theorem compact_cone_strict_return {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3)
    (hu : 1/28 ≤ u) (hw : 0 ≤ w) (hwu : w ≤ u) (hs : u+w ≤ 1/3) :
    ∃ b : Bool, ∃ ds : List ℤ, Admissible ds ∧ 1 ≤ ds.length ∧ ds.length ≤ 3 ∧
      |(run x (source x b u w) ds).1| < 3/(x-1) ∧
      |(run x (source x b u w) ds).2| < radiusV x := by
  obtain ⟨b,ds,hd,hn,hn3,hp,hv⟩ := compact_cone_return hl hr.le hu hw hwu hs
  have hm : 0 < margin x := by unfold margin; linarith
  exact ⟨b,ds,hd,hn,hn3,by linarith,by linarith⟩

end ArithmeticTopology.ConeReturn

#print axioms ArithmeticTopology.ConeReturn.compact_cone_bounded_return
#print axioms ArithmeticTopology.ConeReturn.compact_cone_strict_return
