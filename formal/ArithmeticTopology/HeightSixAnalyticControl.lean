import ArithmeticTopology.HeightSixAnalyticBounds
import ArithmeticTopology.HeightSixEntryPerturbation

/-! Assembly of the concrete trimmed-rectangle return and entry obligations
into membership in the actual complex core interior. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixAnalyticWords
open ParameterPersistence HeightSixJetPerturbation HeightSixBufferedControl
open HeightSixShortWordControl HeightSixEntryPerturbation

private theorem lift_word (ds : List ℤ) (hd : ∀ d ∈ ds, |d| ≤ 6) :
    ∃ es : List {d : ℤ // |d| ≤ 6}, es.map Subtype.val = ds := by
  induction ds with
  | nil => exact ⟨[],rfl⟩
  | cons d ds ih =>
    obtain ⟨es,he⟩ := ih (fun e hm => hd e (by simp [hm]))
    exact ⟨⟨d,hd d (by simp)⟩::es,by simp [he]⟩

theorem interior_of_certificates {c : ℂ}
    (hl : (137:ℝ)/50 ≤ c.re) (hr : c.re ≤ (2999:ℝ)/1000)
    (hy : |c.im| ≤ (1:ℝ)/1000000)
    (hreturn : ∀ s ∈ K c.re, ∃ ds : List ℤ,
      (∀ d ∈ ds, |d| ≤ 6) ∧ 0 < ds.length ∧ ds.length ≤ 7 ∧
      ∀ t : ℝ × ℝ, close (1/1000000) t
        (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) ds s) → t ∈ K c.re)
    (hentry : ∃ entry : List ℤ, (∀ d ∈ entry, |d| ≤ 6) ∧ entry.length ≤ 16 ∧
      ∀ t : ℝ × ℝ, close (1/100) t
        (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) entry (1,1)) → t ∈ K c.re) :
    c ∈ interior (coreClosure 6) := by
  obtain ⟨entry,hadm,hn,hent⟩ := hentry
  have hentrymem := hent
    (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) entry (1,1))
    (by norm_num [close])
  have hprefix := prefix_box_from_end hl entry hadm (1,1) (box_K hl hentrymem)
  have herr := entry_error16 hl hr hy entry hn hprefix
  have hland := interior_of_close (by norm_num : (1:ℝ)/200 < 1/100)
    herr (fun t hp hv => hent t ⟨hp,hv⟩)
  obtain ⟨es,hes⟩ := lift_word entry hadm
  have hc : 1 < ‖c‖ := lt_of_lt_of_le (by linarith : 1 < c.re) (Complex.re_le_norm c)
  apply FiniteWordPersistence.strict_jet_word_control_interior_core hc
    (ne_of_gt (by linarith : 0 < c.re)) 6 (by norm_num) (K c.re) (compact_K _) ?_ es ?_
  · intro s hs
    obtain ⟨ds,hd,hn,hn7,hret⟩ := hreturn s hs
    have hmem := hret
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d:ℝ)) ds s)
      (by norm_num [close])
    have he := short_word_error hl hr hy ds hd hn7 s (box_K hl hmem)
    have hlnd := interior_of_close (by norm_num : (1:ℝ)/5000000 < 1/1000000)
      he (fun t hp hv => hret t ⟨hp,hv⟩)
    obtain ⟨ws,hws⟩ := lift_word ds hd
    refine ⟨ws,?_,?_⟩
    · intro hz
      simp only [hz,List.map_nil] at hws
      rw [←hws] at hn
      simp at hn
    · simpa only [←hws,ParameterPersistence.run_map] using hlnd
  · simpa only [←hes,ParameterPersistence.run_map] using hland

end ArithmeticTopology.HeightSixAnalyticWords
#print axioms ArithmeticTopology.HeightSixAnalyticWords.interior_of_certificates
