import ArithmeticTopology.HeightTwoRhoStrictReturn

/-! The strict diamond return itself persists, with its interior conclusion. -/
noncomputable section
open Set Filter
open scoped Topology
namespace ArithmeticTopology.HeightTwoComplexReturn
open HeightTwoDiamond HeightTwoDiamondTransfer ParameterPersistence

private theorem real_run (x:ℝ) (ds:List ℤ) (s:ℝ×ℝ) :
    InvariantOrbits.run (jetStep (x:ℂ)) ds s=CentralWords.run x s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [InvariantOrbits.run,CentralWords.run,jetStep_real,ih]
    rfl

/-- Every actual strict real diamond return persists uniformly over the
whole compact diamond, retaining strict interior landing. -/
theorem near_real {x:ℝ} (hx:x≠0) (hret:HeightTwoStrictPersistence.StrictReturnAt x) :
    ∀ᶠ c:ℂ in 𝓝 (x:ℂ), ∀s:ℝ×ℝ,diamond s →
      ∃ds:List ℤ,Admissible ds ∧ 0<ds.length ∧
        InvariantOrbits.run (jetStep c) ds s∈interior {t:ℝ×ℝ|diamond t} := by
  apply (HeightTwoDiamondTopology.compact_sublevel 1).eventually_forall_of_forall_eventually
  intro s hs
  obtain ⟨ds,hd,hn,hland⟩ := hret s hs
  have he : InvariantOrbits.run (jetStep (x:ℂ)) ds s∈interior {t:ℝ×ℝ|diamond t} := by
    rw [real_run]
    exact HeightTwoDiamondTopology.strict_size_interior hland
  have hcont := word_continuousAt (x:ℂ) (by simpa using hx) ds s
  exact (hcont.eventually (isOpen_interior.eventually_mem he)).mono
    (fun _ hp=>⟨ds,hd,hn,hp⟩)

/-- Unconditional complex-neighborhood strict returns at the exact
tribonacci endpoint, supplied by the checked final rational return band. -/
theorem near_rho :
    ∀ᶠ c:ℂ in 𝓝 (TribonacciParameter.rho:ℂ), ∀s:ℝ×ℝ,diamond s →
      ∃ds:List ℤ,Admissible ds ∧ 0<ds.length ∧
        InvariantOrbits.run (jetStep c) ds s∈interior {t:ℝ×ℝ|diamond t} :=
  near_real (by have h:=TribonacciParameter.rho_bounds.1; linarith)
    HeightTwoRhoStrictReturn.strict_return

end ArithmeticTopology.HeightTwoComplexReturn
#print axioms ArithmeticTopology.HeightTwoComplexReturn.near_real
#print axioms ArithmeticTopology.HeightTwoComplexReturn.near_rho
