import ArithmeticTopology.TerminalNoncentralEntry
import ArithmeticTopology.TerminalOuterHighEntry

/-! All phases of the terminal first scale have actual legal entry words. -/
noncomputable section
namespace ArithmeticTopology.TerminalEntryComplete
open CentralWords TerminalWedge TerminalRenewal

/-- The three phase constructions exhaust the first terminal scale. -/
theorem entry_at_scale {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (hal : 1/5 ≤ aParam x M) (ha : aParam x M < x/5) :
    ∃ ds : List ℤ, Admissible ds ∧ rectangle x (run x (1,1) ds) := by
  by_cases hdesc : 1/2 ≤ aParam x M
  · obtain ⟨k,_,hd,he⟩ := TerminalNoncentralEntry.descending_entry hl hr hM ha hdesc
    exact ⟨baseWord M ++ List.replicate k (-2),hd,he⟩
  have hau : aParam x M ≤ 1/2 := le_of_lt (lt_of_not_ge hdesc)
  by_cases hhigh : upperLevel x < sOffset x M+2*qOffset x M
  · exact TerminalOuterHighEntry.outer_high_entry hl hr hM hal hau ha hhigh
  by_cases houter : tParam x M ≤ -4/5
  · apply TerminalNoncentralEntry.outer_low_entry hl hr hM hal hau ha houter
    simpa [TerminalNoncentralEntry.phase] using le_of_not_gt hhigh
  have hT : tParam x M ≤ 0 := by
    unfold tParam
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) M) (by linarith)
  obtain ⟨ds,hd,hp,hv⟩ := FiniteScale.actual_central18_moving_entry x M hM hl hr
    (le_of_lt (lt_of_not_ge houter)) hT
  exact ⟨ds,hd,hp.le,hv.le⟩

/-- Every parameter in the stated terminal neighborhood selects its own
finite height-six entry word; no scale or phase premise remains. -/
theorem terminal_entry {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3)
    (hδ : delta x ≤ 1/(5*3^15)) :
    ∃ ds : List ℤ, Admissible ds ∧ rectangle x (run x (1,1) ds) := by
  obtain ⟨M,hM,hal,ha⟩ := TerminalEntry.first_scale hl hr hδ
  exact entry_at_scale hl hr hM hal ha

end ArithmeticTopology.TerminalEntryComplete
#print axioms ArithmeticTopology.TerminalEntryComplete.entry_at_scale
#print axioms ArithmeticTopology.TerminalEntryComplete.terminal_entry
