import ArithmeticTopology.CompactBandBounds
import ArithmeticTopology.TerminalPaths

/-! Concatenation and reflection of actual controlled terminal return paths. -/
noncomputable section
namespace ArithmeticTopology.CompactBandPaths
open CentralWords TerminalRenewal TerminalWedge TerminalBounds ConeWords

def Returns (x : ℝ) (s : ℝ × ℝ) : Prop :=
  ∃ ds : List ℤ, 0 < ds.length ∧ Admissible ds ∧
    (∀ k, bounded 32658 (run x s (ds.take k))) ∧ rectangle x (run x s ds)

def PairReturns (x u w : ℝ) : Prop :=
  Returns x (source x false u w) ∨ Returns x (source x true u w)

theorem prepend_return {x : ℝ} (s : ℝ × ℝ) (ds : List ℤ)
    (hd : Admissible ds) (hb : ∀ k, bounded 32658 (run x s (ds.take k)))
    (hr : Returns x (run x s ds)) : Returns x s := by
  obtain ⟨es,hn,he,heb,her⟩ := hr
  refine ⟨ds++es,by simpa using Nat.lt_add_left ds.length hn,?_,?_,?_⟩
  · intro d hd'
    rcases List.mem_append.mp hd' with h | h
    · exact hd d h
    · exact he d h
  · intro k
    rw [List.take_append_eq_append_take]
    by_cases hk : k ≤ ds.length
    · rw [Nat.sub_eq_zero_of_le hk,List.take_zero,List.append_nil]
      exact hb k
    · rw [List.take_of_length_le (by omega : ds.length ≤ k),run_append]
      exact heb (k-ds.length)
  · simpa only [run_append] using her

theorem returns_of_short {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ 3)
    (s : ℝ × ℝ) (hs : bounded 3 s) (ds : List ℤ)
    (hn : 0 < ds.length) (hd : Admissible ds) (hn3 : ds.length ≤ 5)
    (hend : rectangle x (run x s ds)) : Returns x s :=
  ⟨ds,hn,hd,fun k => CompactBandBounds.five_prefix_bound hx hr s hs ds hd hn3 k,hend⟩

private theorem central_run_eq (x : ℝ) (ds : List ℤ) (s : ℝ × ℝ) :
    InvariantOrbits.run (fun d s => step x s d) ds s = run x s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih => exact ih (step x s d)

private theorem bounded_return_of_prefix (x : ℝ) (s : ℝ × ℝ) (ds : List ℤ)
    (hb : ∀ k, bounded 32658 (run x s (ds.take k)))
    (hend : rectangle x (run x s ds)) :
    InvariantOrbits.BoundedReturn (fun d s => step x s d)
      (bounded 32658) (rectangle x) ds s := by
  apply (InvariantOrbits.boundedReturn_iff _ _ _ _ _).mpr
  constructor
  · intro t ht
    obtain ⟨k,_,rfl⟩ := intermediate_prefix _ ds s t ht
    rw [central_run_eq]
    exact hb k
  · rw [central_run_eq]
    exact hend

theorem returns_bounded_return {x : ℝ} {s : ℝ × ℝ} (h : Returns x s) :
    ∃ ds : List ℤ, 0 < ds.length ∧ Admissible ds ∧
      InvariantOrbits.BoundedReturn (fun d s => step x s d)
        (bounded 32658) (rectangle x) ds s := by
  obtain ⟨ds,hn,hd,hb,he⟩ := h
  exact ⟨ds,hn,hd,bounded_return_of_prefix x s ds hb he⟩

theorem run_reflection (x : ℝ) (s : ℝ × ℝ) (ds : List ℤ) :
    run x (-s.1,-s.2) (ds.map (fun d => -d)) =
      (-(run x s ds).1,-(run x s ds).2) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simpa only [List.map_cons,run,step_reflection] using ih (step x s d)

theorem returns_reflection {x : ℝ} {s : ℝ × ℝ} (h : Returns x s) :
    Returns x (-s.1,-s.2) := by
  obtain ⟨ds,hn,hd,hb,he⟩ := h
  refine ⟨ds.map (fun d => -d),by simpa using hn,?_,?_,?_⟩
  · intro d hd'
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hd'
    have hh := hd e hem
    omega
  · intro k
    rw [← List.map_take,run_reflection]
    simpa only [bounded,abs_neg] using hb k
  · rw [run_reflection,rectangle_reflection]
    exact he

/-- A selected first crossing has bounded intermediate states in both the
capture and renewal alternatives. A renewal is connected to its parent by
the actual words, so every return from the new pair yields a parent return. -/
theorem bounded_renewal_dichotomy {x u w : ℝ}
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (huH : u < coneLevel x) :
    Returns x (source x false u w) ∨
      ∃ un wn : ℝ, 0 < wn ∧ wn ≤ un ∧ un < wedgeWidth x ∧ x^2*u ≤ un ∧
        (PairReturns x un wn → Returns x (source x false u w)) := by
  have hx : 0 < x := by linarith
  have hx1 : x-1 ≠ 0 := by linarith
  obtain ⟨m,hm,hc,ha,hcm,hbound⟩ := CompactBandBounds.bounded_first_crossing hl hr hu hw hwu huH
  have ha0 : 0 ≤ excursionA x u m := by unfold excursionA; positivity
  have hword (j : ℤ) (hj : j=2 ∨ j=3 ∨ j=4) :
      Admissible (List.replicate m (-2) ++ [-1,-j-2]) ∧
      ∀ k, bounded 32658 (run x (source x false u w)
        ((List.replicate m (-2) ++ [-1,-j-2]).take k)) := by
    refine ⟨(exit_words_admissible m j hj).1,?_⟩
    have hsuffix : Admissible [-1,-j-2] := by
      rcases hj with rfl | rfl | rfl <;> norm_num [Admissible]
    intro k
    have hsmall := excursion_exit_prefix_bound hx.le hr _ m hbound _ hsuffix (by simp) k
    exact ⟨hsmall.1.trans (by norm_num),hsmall.2.trans (by norm_num)⟩
  have hc_return (j : ℤ) (hj : j=2 ∨ j=3 ∨ j=4)
      (hret : rectangle x (run x
        (centerP x+excursionA x u m,radiusV x+excursionC x u w m-2*excursionA x u m)
        [-1,-j-2])) : Returns x (source x false u w) := by
    refine ⟨List.replicate m (-2) ++ [-1,-j-2],by simp,(hword j hj).1,(hword j hj).2,?_⟩
    change rectangle x (run x (centerP x+u,radiusV x+w) _)
    rwa [run_append,excursion_formula hx1]
  by_cases hcU : excursionC x u w m ≤ upperLevel x
  · obtain ⟨j,hj,hp,hv⟩ := CompactBandRenewal.low_capture hl hr ha0 ha hc hcU
    apply Or.inl
    apply hc_return j (by rcases hj with rfl | rfl <;> simp)
    exact ⟨hp,hv⟩
  · have hcU' : upperLevel x < excursionC x u w m := lt_of_not_ge hcU
    by_cases haT : captureLevel x ≤ excursionA x u m
    · apply Or.inl
      apply hc_return 2 (by simp)
      simpa using CompactBandRenewal.high_capture hl hr haT ha hcU' hcm
    · have haT' : excursionA x u m < captureLevel x := lt_of_not_ge haT
      let un := x^2*excursionA x u m+(3-x)
      let wn := x^2*excursionC x u w m+3-2*x
      obtain ⟨hwn,hwu',hun,hgrow⟩ := CompactBandRenewal.renewed_wedge hl hr hu hcU' haT' hcm
      refine Or.inr ⟨un,wn,hwn,hwu',hun,hgrow,?_⟩
      intro hpair
      obtain ⟨_,_,hup,hlo⟩ := renewal_words hx1 u w m
      rcases hpair with h | h
      · have he : run x (source x false u w)
            (List.replicate m (-2) ++ [-1,-5]) = source x false un wn := hup
        apply prepend_return _ (List.replicate m (-2) ++ [-1,-5])
        · simpa using (hword 3 (by simp)).1
        · simpa using (hword 3 (by simp)).2
        · rwa [he]
      · have he : run x (source x false u w)
            (List.replicate m (-2) ++ [-1,-4]) = source x true un wn := hlo
        apply prepend_return _ (List.replicate m (-2) ++ [-1,-4])
        · simpa using (hword 2 (by simp)).1
        · simpa using (hword 2 (by simp)).2
        · rwa [he]

abbrev Digit := {d : ℤ // -6 ≤ d ∧ d ≤ 6}

/-- Lifting a certified integer word to the digit subtype preserves its
length and every actual bounded-return state. -/
theorem lift_bounded_return {x : ℝ} (ds : List ℤ) (s : ℝ × ℝ)
    (hd : Admissible ds)
    (hr : InvariantOrbits.BoundedReturn (fun d s => step x s d)
      (bounded 32658) (rectangle x) ds s) :
    ∃ es : List Digit, es.length = ds.length ∧
      InvariantOrbits.BoundedReturn (fun d : Digit => fun s => step x s d.val)
        (bounded 32658) (rectangle x) es s := by
  induction ds generalizing s with
  | nil => exact ⟨[],rfl,hr⟩
  | cons d ds ih =>
    have hdtail : Admissible ds := fun e he => hd e (by simp [he])
    obtain ⟨es,hlen,hret⟩ := ih (step x s d) hdtail hr.2
    refine ⟨(⟨d,hd d (by simp)⟩ : Digit)::es,by simpa using hlen,?_⟩
    exact ⟨hr.1,hret⟩

end ArithmeticTopology.CompactBandPaths
#print axioms ArithmeticTopology.CompactBandPaths.prepend_return
#print axioms ArithmeticTopology.CompactBandPaths.returns_of_short
#print axioms ArithmeticTopology.CompactBandPaths.returns_bounded_return
#print axioms ArithmeticTopology.CompactBandPaths.run_reflection
#print axioms ArithmeticTopology.CompactBandPaths.returns_reflection
#print axioms ArithmeticTopology.CompactBandPaths.bounded_renewal_dichotomy
#print axioms ArithmeticTopology.CompactBandPaths.lift_bounded_return
