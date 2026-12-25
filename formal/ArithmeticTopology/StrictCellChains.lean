import ArithmeticTopology.PronicFixedCells

noncomputable section
namespace ArithmeticTopology.StrictCellChains
open PronicFixedCells

def LowerReady (q : ℝ) (c : Cell) (T : ℝ) := lowerV q c<T ∧ lowerS q c<T
def UpperReady (q : ℝ) (c : Cell) (T : ℝ) := T<upperV q c ∧ T<upperS q c
/-- Each lower endpoint of the next cell precedes each upper endpoint of its predecessor. -/
def Linked (q : ℝ) (a b : Cell) :=
  lowerV q b<upperV q a ∧ lowerV q b<upperS q a ∧
  lowerS q b<upperV q a ∧ lowerS q b<upperS q a

private theorem advance {q T : ℝ} {a b : Cell}
    (ha : LowerReady q a T) (hab : Linked q a b) :
    Inside q a T ∨ LowerReady q b T := by
  obtain ⟨haV,haS⟩ := ha
  obtain ⟨hVV,hVS,hSV,hSS⟩ := hab
  by_cases hv : T<upperV q a
  · by_cases hs : T<upperS q a
    · exact Or.inl ⟨haV,haS,hv,hs⟩
    · exact Or.inr ⟨hVS.trans_le (le_of_not_gt hs),hSS.trans_le (le_of_not_gt hs)⟩
  · exact Or.inr ⟨hVV.trans_le (le_of_not_gt hv),hSV.trans_le (le_of_not_gt hv)⟩

/-- A finite linked chain covers every point above its first lower endpoints
and below its last upper endpoints. No monotonicity of the endpoints is required. -/
theorem cover {q T : ℝ} (cells : ℕ → Cell) (n : ℕ)
    (hfirst : LowerReady q (cells 0) T) (hlast : UpperReady q (cells n) T)
    (hlinks : ∀i<n, Linked q (cells i) (cells (i+1))) :
    ∃i≤n, Inside q (cells i) T := by
  by_contra h
  have hn : ∀i≤n, ¬Inside q (cells i) T := by
    intro i hi hc
    exact h ⟨i,hi,hc⟩
  have hr : ∀i≤n, LowerReady q (cells i) T := by
    intro i
    induction i with
    | zero => intro _; exact hfirst
    | succ i ih =>
      intro hi
      exact (advance (ih (by omega)) (hlinks i (by omega))).resolve_left (hn i (by omega))
  exact hn n le_rfl ⟨(hr n le_rfl).1,(hr n le_rfl).2,hlast.1,hlast.2⟩

end ArithmeticTopology.StrictCellChains
#print axioms ArithmeticTopology.StrictCellChains.cover
