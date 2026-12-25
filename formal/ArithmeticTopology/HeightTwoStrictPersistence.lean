import ArithmeticTopology.HeightTwoDiamondTopology

/-! Strict finite diamond returns persist for actual complex parameters. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoStrictPersistence
open CentralWords HeightTwoDiamond HeightTwoDiamondTransfer

abbrev Digit := {d:ℤ // |d|≤2}
def StrictReturnAt (x:ℝ) : Prop := ∀s:ℝ×ℝ,diamond s →
  ∃ds:List ℤ,HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ diamondSize (run x s ds)<1

private theorem lift_word (x:ℝ) (ds:List ℤ) (hd:HeightTwoDiamond.Admissible ds) :
    ∃es:List Digit,es.length=ds.length ∧ ∀s:ℝ×ℝ,
      InvariantOrbits.run (fun d:Digit=>InvariantOrbits.realStep x (d.val:ℝ)) es s=run x s ds := by
  induction ds with
  | nil => exact ⟨[],rfl,fun _=>rfl⟩
  | cons d ds ih =>
    obtain ⟨es,hlen,he⟩ := ih (fun e hm=>hd e (by simp [hm]))
    refine ⟨(⟨d,hd d (by simp)⟩:Digit)::es,by simpa using hlen,?_⟩
    intro s
    simp only [InvariantOrbits.run,run,he]
    congr 1

/-- Actual strict entry and variable positive-length strict returns give
interior membership for the whole-plane integer-polynomial core. -/
theorem strict_entry_interior {x:ℝ} (hx:1<x) (hreturn:StrictReturnAt x)
    (entry:List ℤ) (hd:HeightTwoDiamond.Admissible entry)
    (he:diamondSize (run x (1,1) entry)<1) :
    (x:ℂ)∈interior (coreClosure 2) := by
  obtain ⟨es,_,hrun⟩ := lift_word x entry hd
  refine FiniteWordPersistence.strict_real_jet_word_control_interior_core hx 2 (by norm_num)
    {s:ℝ×ℝ|diamond s} (HeightTwoDiamondTopology.compact_sublevel 1) ?_ es ?_
  · intro s hs
    obtain ⟨ds,hadm,hn,hret⟩ := hreturn s hs
    obtain ⟨ws,hwlen,hwrun⟩ := lift_word x ds hadm
    refine ⟨ws,?_,?_⟩
    · intro hempty
      rw [hempty] at hwlen
      simp only [List.length_nil] at hwlen
      omega
    · rw [hwrun]
      exact HeightTwoDiamondTopology.strict_size_interior hret
  · rw [hrun]
    exact HeightTwoDiamondTopology.strict_size_interior he

/-- A closed entry suffices: append its strict return before applying
finite-word parameter persistence. -/
theorem of_entry {x:ℝ} (hx:1<x) (hreturn:StrictReturnAt x)
    (entry:List ℤ) (hd:HeightTwoDiamond.Admissible entry)
    (he:diamond (run x (1,1) entry)) :
    (x:ℂ)∈interior (coreClosure 2) := by
  obtain ⟨ds,hadm,_,hret⟩ := hreturn (run x (1,1) entry) he
  refine strict_entry_interior hx hreturn (entry++ds) ?_ ?_
  · intro d hm
    rcases List.mem_append.mp hm with hm|hm
    · exact hd d hm
    · exact hadm d hm
  · simpa only [run_append] using hret

end ArithmeticTopology.HeightTwoStrictPersistence
#print axioms ArithmeticTopology.HeightTwoStrictPersistence.strict_entry_interior
#print axioms ArithmeticTopology.HeightTwoStrictPersistence.of_entry
