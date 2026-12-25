import ArithmeticTopology.TerminalEntryComplete
import ArithmeticTopology.TerminalOrbit
import ArithmeticTopology.FiniteEntryOrbit

/-! Actual terminal height-six double zeros, including the endpoint. -/
noncomputable section
namespace ArithmeticTopology.TerminalDoubleZero
open CentralWords TerminalWedge TerminalBounds FiniteEntryOrbit

def HasIntegerDoubleZero (x : ℝ) : Prop :=
  ∃ d : ℕ → ℤ, (∀ n, -6 ≤ d n ∧ d n ≤ 6) ∧
    Continuation.complexDigitFunction (fun n => (d n : ℝ)) (x⁻¹ : ℝ) = 0 ∧
    HasDerivAt (Continuation.complexDigitFunction (fun n => (d n : ℝ))) 0
      (x⁻¹ : ℝ)

/-- An actual finite entry into the proved terminal return rectangle suffices;
the infinite continuation and complex double zero are constructed. -/
theorem of_entry {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (he : ∃ ds : List ℤ, Admissible ds ∧ rectangle x (run x (1,1) ds)) :
    HasIntegerDoubleZero x := by
  obtain ⟨ds,hd,he⟩ := he
  have ho : HasBoundedOrbit x (run x (1,1) ds) := by
    obtain ⟨states,digits,hzero,hbound,hadm,hstep⟩ :=
      TerminalOrbit.rectangle_bounded_orbit hl hr _ he
    exact ⟨906,states,digits,hzero,hbound,hadm,hstep⟩
  exact complex_double_zero (by linarith) (prepend x (1,1) ds hd ho)

/-- At x=3 the explicit digits 5,-4,-4,... give the endpoint double zero. -/
theorem endpoint : HasIntegerDoubleZero 3 := by
  have he : HasBoundedOrbit 3 (run 3 (1,1) [5]) := by
    refine ⟨2,(fun _ => (-2,1)),(fun _ => -4),?_,?_,?_,?_⟩
    · norm_num [run,step]
    · intro n
      norm_num [bounded]
    · intro n
      norm_num
    · intro n
      norm_num [step]
  apply complex_double_zero (by norm_num : (1:ℝ)<3)
  apply prepend 3 (1,1) [5] _ he
  intro d hd
  have heq : d = 5 := List.mem_singleton.mp hd
  subst d
  norm_num

/-- A complete interval of actual bounded-integer-coefficient complex double
zeros reaches the exceptional endpoint. This assertion is about double zeros;
conversion to active-core membership is a separate persistence theorem. -/
theorem terminal_interval {x : ℝ} (hl : 3-1/(5*3^15) ≤ x) (hr : x ≤ 3) :
    HasIntegerDoubleZero x := by
  by_cases he : x = 3
  · subst x
    exact endpoint
  have hsmall : (2999:ℝ)/1000 ≤ 3-1/(5*3^15) := by norm_num
  have hx : (2999:ℝ)/1000 ≤ x := hsmall.trans hl
  apply of_entry hx hr
  apply TerminalEntryComplete.terminal_entry hx (lt_of_le_of_ne hr he)
  dsimp [delta]
  linarith

end ArithmeticTopology.TerminalDoubleZero
#print axioms ArithmeticTopology.TerminalDoubleZero.of_entry
#print axioms ArithmeticTopology.TerminalDoubleZero.endpoint
#print axioms ArithmeticTopology.TerminalDoubleZero.terminal_interval
