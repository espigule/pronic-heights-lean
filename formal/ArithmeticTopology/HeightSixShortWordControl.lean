import ArithmeticTopology.HeightSixBufferedControl

/-! Quantitative persistence for a compact control set with short buffered
return words.  Real prefixes are derived backwards from the checked target,
so no unverified intermediate orbit bound is part of the certificate. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixShortWordControl
open ParameterPersistence HeightSixJetPerturbation HeightSixBufferedControl
abbrev Digit := {d : ℤ // |d| ≤ 6}

/-- All prefixes of a legal word with a final point in the real control box
lie in that same box, regardless of the initial state. -/
theorem prefix_box_from_end {x : ℝ} (hx : (137 : ℝ)/50 ≤ x) (ds : List ℤ)
    (hd : ∀ d ∈ ds, |d| ≤ 6) (s : ℝ × ℝ)
    (he : Box (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d : ℝ)) ds s)) :
    ∀ pre post : List ℤ, ds = pre ++ post →
      Box (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d : ℝ)) pre s) := by
  intro pre post hsplit
  apply backward_word hx post
    (fun d hm => hd d (by rw [hsplit]; exact List.mem_append_right _ hm))
  rwa [hsplit,ParameterPersistence.run_append] at he

/-- Seven-digit words have a uniform actual complex error below one fifth
of the proposed square buffer10^-6. -/
theorem short_word_error {c : ℂ} (hl : (137 : ℝ)/50 ≤ c.re)
    (hr : c.re ≤ (2999 : ℝ)/1000) (hy : |c.im| ≤ (1 : ℝ)/1000000)
    (ds : List ℤ) (hd : ∀ d ∈ ds, |d| ≤ 6) (hn : ds.length ≤ 7)
    (s : ℝ × ℝ)
    (he : Box (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d : ℝ)) ds s)) :
    close ((1 : ℝ)/5000000) (InvariantOrbits.run (jetStep c) ds s)
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d : ℝ)) ds s) := by
  have hprefix := prefix_box_from_end hl ds hd s he
  have herr := word_error hl hr hy ds (s := s) (t := s) (e := 0)
    (by norm_num) (by simp [close]) hprefix
  have hp : (6 : ℝ)^ds.length ≤ 6^7 := pow_le_pow_right₀ (by norm_num) hn
  have hp0 : 0 ≤ (6 : ℝ)^ds.length-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have hy2 : c.im^2 ≤ (1 : ℝ)/1000000000000 := by
    have h := mul_self_le_mul_self (abs_nonneg c.im) hy
    nlinarith [sq_abs c.im]
  have hm := mul_le_mul hy2 (show (6 : ℝ)^ds.length-1 ≤ 6^7-1 by linarith)
    hp0 (by norm_num : (0 : ℝ) ≤ 1/1000000000000)
  norm_num at hm
  exact ⟨herr.1.trans (by nlinarith), herr.2.trans (by nlinarith)⟩

private theorem lift_word (ds : List ℤ) (hd : ∀ d ∈ ds, |d| ≤ 6) :
    ∃ es : List Digit, es.map Subtype.val = ds := by
  induction ds with
  | nil => exact ⟨[],rfl⟩
  | cons d ds ih =>
    obtain ⟨es,he⟩ := ih (fun e hm => hd e (by simp [hm]))
    exact ⟨⟨d,hd d (by simp)⟩::es,by simp [he]⟩

/-- A concrete short-word certificate for any compact real control set
proves the manuscript's literal complex half-width10^-6. The fixed buffers
are part of the hypotheses checked by finite polynomial coverage. -/
theorem interior_of_short_word_certificate {c : ℂ}
    (hl : (137 : ℝ)/50 ≤ c.re) (hr : c.re ≤ (2999 : ℝ)/1000)
    (hy : |c.im| ≤ (1 : ℝ)/1000000)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hbox : ∀ s ∈ K, Box s)
    (hreturn : ∀ s ∈ K, ∃ ds : List ℤ,
      (∀ d ∈ ds, |d| ≤ 6) ∧ 0 < ds.length ∧ ds.length ≤ 7 ∧
      ∀ t : ℝ × ℝ, close ((1 : ℝ)/1000000) t
        (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d : ℝ)) ds s) → t ∈ K)
    (entry : List ℤ) (hd : ∀ d ∈ entry, |d| ≤ 6) (hlen : entry.length ≤ 11)
    (hentry : ∀ t : ℝ × ℝ, close ((1 : ℝ)/21700) t
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d : ℝ)) entry (1,1)) → t ∈ K) :
    c ∈ interior (coreClosure 6) := by
  have hentrymem := hentry
    (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d : ℝ)) entry (1,1))
    (by norm_num [close])
  have hprefix := prefix_box_from_end hl entry hd (1,1) (hbox _ hentrymem)
  have herror := entry_error hl hr hy entry hlen hprefix
  have hent := interior_of_close (by norm_num : (1 : ℝ)/25000 < 1/21700)
    herror (fun t hp hv => hentry t ⟨hp,hv⟩)
  obtain ⟨es,hes⟩ := lift_word entry hd
  have hc : 1 < ‖c‖ := lt_of_lt_of_le (by linarith : 1<c.re) (Complex.re_le_norm c)
  apply FiniteWordPersistence.strict_jet_word_control_interior_core hc
    (ne_of_gt (by linarith : 0<c.re)) 6 (by norm_num) K hK ?_ es ?_
  · intro s hs
    obtain ⟨ds,hadm,hn,hn7,hret⟩ := hreturn s hs
    have hmem := hret
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d : ℝ)) ds s)
      (by norm_num [close])
    have herr := short_word_error hl hr hy ds hadm hn7 s (hbox _ hmem)
    have hland := interior_of_close (by norm_num : (1 : ℝ)/5000000 < 1/1000000)
      herr (fun t hp hv => hret t ⟨hp,hv⟩)
    obtain ⟨ws,hws⟩ := lift_word ds hadm
    refine ⟨ws,?_,?_⟩
    · intro hz
      simp only [hz,List.map_nil] at hws
      rw [←hws] at hn
      simp at hn
    · simpa only [←hws,ParameterPersistence.run_map] using hland
  · simpa only [←hes,ParameterPersistence.run_map] using hent

end ArithmeticTopology.HeightSixShortWordControl
#print axioms ArithmeticTopology.HeightSixShortWordControl.prefix_box_from_end
#print axioms ArithmeticTopology.HeightSixShortWordControl.short_word_error
#print axioms ArithmeticTopology.HeightSixShortWordControl.interior_of_short_word_certificate
