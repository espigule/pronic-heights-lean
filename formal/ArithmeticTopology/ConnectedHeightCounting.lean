import ArithmeticTopology.MainClassification
import ArithmeticTopology.PronicSquareCriterion

/-! Literal counting consequences of the actual connected-height classification. -/
noncomputable section
namespace ArithmeticTopology.ConnectedHeightCounting

def heights (H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 H).filter (fun h => IsConnected (coreClosure (h:ℤ)))

theorem heights_eq_pronic (H : ℕ) : heights H = PronicCounting.heights H := by
  ext h
  simp only [heights,PronicCounting.heights,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨hr,(Classification.main_classification h hr.1).mp hc⟩
  · rintro ⟨hr,hp⟩
    exact ⟨hr,(Classification.main_classification h hr.1).mpr hp⟩

theorem count_formula (H : ℕ) :
    (heights H).card = ⌊(1+Real.sqrt (4*(H:ℝ)+1))/2⌋₊ - 1 := by
  rw [heights_eq_pronic,PronicCounting.count_formula]
  rfl

theorem count_error_bound (H : ℕ) :
    |((heights H).card:ℝ)-Real.sqrt H| ≤ 2 := by
  rw [heights_eq_pronic]
  exact PronicCounting.count_error_bound H

theorem connected_iff_odd_square {h : ℕ} (hh : 1 ≤ h) :
    IsConnected (coreClosure (h:ℤ)) ↔ ∃ m : ℕ, Odd m ∧ 4*h+1=m^2 := by
  rw [Classification.main_classification h hh,PronicSquareCriterion.pronic_iff_odd_square hh]

end ArithmeticTopology.ConnectedHeightCounting
#print axioms ArithmeticTopology.ConnectedHeightCounting.heights_eq_pronic
#print axioms ArithmeticTopology.ConnectedHeightCounting.count_formula
#print axioms ArithmeticTopology.ConnectedHeightCounting.count_error_bound
#print axioms ArithmeticTopology.ConnectedHeightCounting.connected_iff_odd_square
