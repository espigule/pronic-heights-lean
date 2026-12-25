import ArithmeticTopology.TerminalEntryComplete
import ArithmeticTopology.CompactEntryData
import ArithmeticTopology.TerminalOrbit
import ArithmeticTopology.FiniteEntryOrbit

/-! Actual finite entry and bounded continuation over the full terminal interval. -/
noncomputable section
namespace ArithmeticTopology.TerminalEntryUniform
open CentralWords TerminalWedge

/-- Every parameter below the terminal endpoint has an actual admissible
finite word from the normalized initial state into the moving rectangle. -/
theorem terminal_finite_entry {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) :
    ∃ ds : List ℤ, Admissible ds ∧ rectangle x (run x (1,1) ds) := by
  by_cases hc : x ≤ 344373767/114791256
  · obtain ⟨ds,hd,hp,hv⟩ := CompactEntryData.compact_entry hl hc
    exact ⟨ds,hd,hp.le,hv.le⟩
  · apply TerminalEntryComplete.terminal_entry hl hr
    have hjoin : (3-1/(5*3^15):ℝ) ≤ 344373767/114791256 := by norm_num
    unfold CentralWords.delta
    linarith [lt_of_not_ge hc]

/-- The full terminal interval has an infinite bounded actual integer-digit
orbit from (1,1), including every state of the constructed finite prefix. -/
theorem terminal_bounded_orbit {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) :
    FiniteEntryOrbit.HasBoundedOrbit x (1,1) := by
  obtain ⟨ds,hd,he⟩ := terminal_finite_entry hl hr
  apply FiniteEntryOrbit.prepend x (1,1) ds hd
  obtain ⟨states,digits,hzero,hbound,hadm,hstep⟩ :=
    TerminalOrbit.rectangle_bounded_orbit hl hr.le (run x (1,1) ds) he
  exact ⟨906,states,digits,hzero,hbound,hadm,hstep⟩

end ArithmeticTopology.TerminalEntryUniform
#print axioms ArithmeticTopology.TerminalEntryUniform.terminal_finite_entry
#print axioms ArithmeticTopology.TerminalEntryUniform.terminal_bounded_orbit
