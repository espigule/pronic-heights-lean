import ArithmeticTopology.HeightTwoCusp
import ArithmeticTopology.HeightTwoShortestEntry

/-! A common parameter window for the two quantitative Tribonacci conclusions.
All existence and interiority inputs are the concrete height-two results. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoQuantitativeMain
open CentralWords TribonacciParameter HeightTwoDiamondTransfer
open HeightTwoShortestEntry WeightedJetPerturbation

/-- The manuscript's quantitative height-two theorem: a square-root cusp
with logarithmic loss lies in the actual core interior, with a legal strict
entry word and the logarithmic asymptotic for the shortest real entry. -/
theorem cusp_and_entry_asymptotic :
    ∃ κ C δ0 : ℝ, 0 < κ ∧ 0 < C ∧ 0 < δ0 ∧ δ0 < 1 ∧
    ∀ δ y : ℝ, 0 < δ → δ < δ0 →
      |y| ≤ κ * Real.sqrt (δ / (1 + Real.log (1 / δ))) →
      (⟨rho - δ, y⟩ : ℂ) ∈ interior (coreClosure 2) ∧
      (∃ ds : List ℤ, HeightTwoDiamond.Admissible ds ∧
        diamondSize (jetRun (⟨rho - δ, y⟩ : ℂ) (1, 1) ds) < 1 ∧
        (ds.length : ℝ) ≤ Real.log (((9 / 80) * rho ^ 3) / δ) / Real.log rho + 6) ∧
      (∃ k, EntryAtLength (rho - δ) k) ∧
      |(entryLength (rho - δ) : ℝ) - Real.log (1 / δ) / Real.log rho| ≤
        C * (1 + Real.log (Real.log (1 / δ))) := by
  obtain ⟨κ, η, hκ, hη, hη1, hcusp⟩ := HeightTwoCusp.interior_width
  obtain ⟨C, ζ, hC, hζ, _, hasym⟩ := HeightTwoShortestEntry.asymptotic
  refine ⟨κ, C, min η ζ, hκ, hC, lt_min hη hζ,
    lt_of_le_of_lt (min_le_left _ _) hη1, ?_⟩
  intro δ y hδ hδ0 hy
  have hδη : δ < η := hδ0.trans_le (min_le_left _ _)
  have hδζ : δ < ζ := hδ0.trans_le (min_le_right _ _)
  obtain ⟨hinterior, hword⟩ := hcusp δ y hδ hδη hy
  obtain ⟨hexists, hlength⟩ := hasym δ hδ hδζ
  exact ⟨hinterior, hword, hexists, hlength⟩

end ArithmeticTopology.HeightTwoQuantitativeMain
#print axioms ArithmeticTopology.HeightTwoQuantitativeMain.cusp_and_entry_asymptotic
