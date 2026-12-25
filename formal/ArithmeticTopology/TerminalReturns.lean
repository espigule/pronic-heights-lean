import ArithmeticTopology.ConeReturn
import ArithmeticTopology.TerminalPaths

/-! Concrete finite returns from the full moving terminal rectangle. -/
noncomputable section
namespace ArithmeticTopology.TerminalReturns
open CentralWords TerminalRenewal TerminalWedge TerminalBounds ConeWords ConeCover TerminalPaths

theorem large_wedge_return {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (huW : u < wedgeWidth x)
    (huH : coneLevel x ≤ u) : PairReturns x u w := by
  have hb := paired_states_bounded hl hr hu.le huW.le hw hwu
  by_cases hs : u+w ≤ 1/3
  · have hH := (terminal_bounds hl hr).2.1
    obtain ⟨b,ds,hd,hn,hn3,hm⟩ := compact_cone_return hl hr (by linarith) hw hwu hs
    have hmargin : 0 ≤ margin x := by unfold margin; linarith
    have he : rectangle x (run x (source x b u w) ds) := by
      obtain ⟨hp,hv⟩ := hm
      constructor <;> linarith
    cases b
    · exact Or.inl (returns_of_short (by linarith) hr _ hb.1 ds (by omega) hd hn3 he)
    · exact Or.inr (returns_of_short (by linarith) hr _ hb.2 ds (by omega) hd hn3 he)
  · have hc := (terminal_bounds hl hr).2.2.1
    obtain ⟨d,hd,hp,hv⟩ := fast_return hl hr hu.le huW.le hwu (by linarith)
    have hlegal : Admissible [d] := by
      rcases hd with rfl | rfl <;> norm_num [Admissible]
    exact Or.inr (returns_of_short (by linarith) hr _ hb.2 [d] (by simp)
      hlegal (by simp) ⟨hp,hv⟩)

/-- Actual controlled renewals cannot avoid the proved compact-cone and
large-sum captures indefinitely. Thus every positive terminal wedge pair
has a finite legal return, with a bound on all intermediate states. -/
theorem terminal_pair_return {x u w : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (huW : u < wedgeWidth x) :
    PairReturns x u w := by
  classical
  by_contra hnone
  let Bad := {p : ℝ × ℝ // 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧
    p.1 < wedgeWidth x ∧ ¬ PairReturns x p.1 p.2}
  have hnext (p : Bad) : ∃ q : Bad, x^2*p.val.1 ≤ q.val.1 := by
    obtain ⟨hp,hw',hwu',hW,hbad⟩ := p.property
    have hH : p.val.1 < coneLevel x := by
      by_contra h
      exact hbad (large_wedge_return hl hr hp hw' hwu' hW (le_of_not_gt h))
    rcases bounded_renewal_dichotomy hl hr hp hw' hwu' hH with hret | hnew
    · exact (hbad (Or.inl hret)).elim
    · obtain ⟨un,wn,hwn,hwnu,hun,hgrow,htransfer⟩ := hnew
      have hbad' : ¬ PairReturns x un wn := by
        intro hret
        exact hbad (Or.inl (htransfer hret))
      refine ⟨⟨(un,wn),?_⟩,hgrow⟩
      exact ⟨by linarith,hwn.le,hwnu,hun,hbad'⟩
  let next : Bad → Bad := fun p => Classical.choose (hnext p)
  let orbit : ℕ → Bad := Nat.rec ⟨(u,w),hu,hw,hwu,huW,hnone⟩ (fun _ p => next p)
  have hstart : 0 < (orbit 0).val.1 := hu
  have hstep : ∀ n, x^2*(orbit n).val.1 ≤ (orbit (n+1)).val.1 := by
    intro n
    exact Classical.choose_spec (hnext (orbit n))
  obtain ⟨n,hn⟩ := renewal_exhaustion (by nlinarith : 2 ≤ x^2)
    (fun n => (orbit n).val.1) hstart hstep (H := wedgeWidth x)
  exact (not_le_of_gt (orbit n).property.2.2.2.1) hn

theorem upper_rectangle_return {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (s : ℝ × ℝ) (hs : rectangle x s) (hv : 0 ≤ s.2) : Returns x s := by
  have hb := rectangle_states_bounded hl s hs
  obtain ⟨k,hk,hkm,hret⟩ := rectangle_to_wedge hl hr s hs hv
  have hsingle (d : ℤ) (hd : |d| ≤ 6) : Admissible [d] := by
    intro e he
    have heq : e=d := by simpa using he
    subst e
    exact abs_le.mp hd
  rcases hret with hret | ⟨u,w,hw,hwu,huW,huword,hlword⟩
  · exact returns_of_short (by linarith) hr s hb [k] (by simp) (hsingle k hk)
      (by simp) hret
  · have hpair := terminal_pair_return hl hr (by linarith) hw.le hwu huW
    rcases hpair with h | h
    · apply prepend_return s [k-1] (hsingle (k-1) hkm)
      · exact fun n => short_prefix_bound (by linarith) hr s hb [k-1]
          (hsingle (k-1) hkm) (by simp) n
      · change Returns x (step x s (k-1))
        rwa [huword]
    · apply prepend_return s [k] (hsingle k hk)
      · exact fun n => short_prefix_bound (by linarith) hr s hb [k]
          (hsingle k hk) (by simp) n
      · change Returns x (step x s k)
        rwa [hlword]

/-- Every point of the whole moving rectangle, including its boundary,
returns by a nonempty legal word whose intermediate states are bounded906. -/
theorem rectangle_return {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (s : ℝ × ℝ) (hs : rectangle x s) : Returns x s := by
  by_cases hv : 0 ≤ s.2
  · exact upper_rectangle_return hl hr s hs hv
  · have ht : rectangle x (-s.1,-s.2) := (rectangle_reflection x s).mpr hs
    have h := upper_rectangle_return hl hr (-s.1,-s.2) ht (by simp; linarith)
    simpa only [neg_neg] using returns_reflection h

theorem rectangle_bounded_return {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (s : ℝ × ℝ) (hs : rectangle x s) :
    ∃ ds : List ℤ, 0 < ds.length ∧ Admissible ds ∧
      InvariantOrbits.BoundedReturn (fun d s => step x s d)
        (bounded 906) (rectangle x) ds s :=
  returns_bounded_return (rectangle_return hl hr s hs)

end ArithmeticTopology.TerminalReturns
#print axioms ArithmeticTopology.TerminalReturns.terminal_pair_return
#print axioms ArithmeticTopology.TerminalReturns.rectangle_bounded_return
