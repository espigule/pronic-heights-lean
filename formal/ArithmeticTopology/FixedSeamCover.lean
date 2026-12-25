import ArithmeticTopology.FixedSeamAnnuli
import ArithmeticTopology.FixedSeamW2W1
import ArithmeticTopology.FixedSeamW1R1
import ArithmeticTopology.FixedSeamR1R0
import ArithmeticTopology.FixedSeamPU1
import ArithmeticTopology.FixedSeamZero
import ArithmeticTopology.StrictCellChains

noncomputable section
namespace ArithmeticTopology.FixedSeamCover
open PronicFixedCells FixedSeamGuards StrictCellChains

private def leftCells (q : ℝ) : ℕ → Cell
  | 0 => W2 q
  | 1 => W1 q
  | 2 => R1 q
  | _ => R0 q

private theorem left_links {q : ℝ} (hq : 8≤q) (i : ℕ) (hi : i<3) :
    Linked q (leftCells q i) (leftCells q (i+1)) := by
  have hc : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases hc with rfl|rfl|rfl
  · dsimp [leftCells,Linked]
    have h0:=W2_W1_2_0 hq; have h1:=W2_W1_2_1 hq
    have h2:=W2_W1_3_0 hq; have h3:=W2_W1_3_1 hq
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · dsimp [leftCells,Linked]
    have h0:=W1_R1_2_0 hq; have h1:=W1_R1_2_1 hq
    have h2:=W1_R1_3_0 hq; have h3:=W1_R1_3_1 hq
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · dsimp [leftCells,Linked]
    have h0:=R1_R0_2_0 hq; have h1:=R1_R0_2_1 hq
    have h2:=R1_R0_3_0 hq; have h3:=R1_R0_3_1 hq
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private theorem left_start {q T : ℝ} (hq : 8≤q) (hT : WTarget q≤T) :
    LowerReady q (W2 q) T := by
  have hpos : 0<D4 q := by
    unfold D4
    have hh : 0<q-1/2 := by linarith
    positivity
  have hv:=W_target_lowerV hq
  have hs:=W_target_lowerS hq
  have ev : lowerV q (W2Target q)=lowerV q (W2 q)+D4 q := by
    dsimp [lowerV,W2Target,W2,WCell]; ring
  have es : lowerS q (W2Target q)=lowerS q (W2 q)+D4 q := by
    dsimp [lowerS,W2Target,W2,WCell]; ring
  rw [ev] at hv
  rw [es] at hs
  exact ⟨by linarith,by linarith⟩

/-- The complete left handoff, including the required domain for return cells. -/
theorem left_cover {q T : ℝ} (hq : 8≤q) (hlo : WTarget q≤T) (hhi : T≤-1/2) :
    Inside q (W2 q) T ∨ Inside q (W1 q) T ∨
      (-2/3<T ∧ (Inside q (R1 q) T ∨ Inside q (R0 q) T)) := by
  have hf : LowerReady q (leftCells q 0) T := left_start hq hlo
  by_cases ht : T≤-2/3
  · have hl : UpperReady q (leftCells q 1) T := by
      have hv:=R1_domain_0 hq
      have hs:=R1_domain_1 hq
      exact ⟨by dsimp [leftCells]; linarith,by dsimp [leftCells]; linarith⟩
    obtain ⟨i,hi,hc⟩ := cover (leftCells q) 1 hf hl (fun i hi => left_links hq i (by omega))
    have hi' : i=0 ∨ i=1 := by omega
    rcases hi' with rfl|rfl
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  · have hl : UpperReady q (leftCells q 3) T := by
      have hv:=R0_half_upperV hq
      have hs:=R0_half_upperS hq
      exact ⟨by dsimp [leftCells]; linarith,by dsimp [leftCells]; linarith⟩
    obtain ⟨i,hi,hc⟩ := cover (leftCells q) 3 hf hl (left_links hq)
    have hi' : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hi' with rfl|rfl|rfl|rfl
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr ⟨lt_of_not_ge ht,Or.inl hc⟩)
    · exact Or.inr (Or.inr ⟨lt_of_not_ge ht,Or.inr hc⟩)

private def rightCells (q : ℝ) : ℕ → Cell
  | 0 => P q
  | _ => U1 q

/-- The complete right handoff from the central origin to the variable layer. -/
theorem right_cover {q T : ℝ} (hq : 8≤q) (hlo : 0≤T) (hhi : T≤UTarget q) :
    Inside q (P q) T ∨ Inside q (U1 q) T := by
  have hqpos : 0<q := by linarith
  have hd : 0<D4 q := by
    unfold D4
    have hh : 0<q-1/2 := by linarith
    positivity
  have hf : LowerReady q (rightCells q 0) T := by
    have hv:=P_zero_0 hq; have hs:=P_zero_1 hq
    exact ⟨by dsimp [rightCells]; linarith,by dsimp [rightCells]; linarith⟩
  have hl : UpperReady q (rightCells q 1) T := by
    have hv:=U_target_upperV hq; have hs:=U_target_upperS hq
    have ev : upperV q (U1Target q)=upperV q (U1 q)-q*D4 q := by
      dsimp [upperV,U1Target,U1,UCell]; ring
    have es : upperS q (U1Target q)=upperS q (U1 q)-q*D4 q := by
      dsimp [upperS,U1Target,U1,UCell]; ring
    rw [ev] at hv
    rw [es] at hs
    have hp : 0<q*D4 q := mul_pos hqpos hd
    exact ⟨by dsimp [rightCells]; linarith,by dsimp [rightCells]; linarith⟩
  have hh : ∀i<1, Linked q (rightCells q i) (rightCells q (i+1)) := by
    intro i hi
    have : i=0 := by omega
    subst i
    have h0:=P_U1_2_0 hq; have h1:=P_U1_2_1 hq
    have h2:=P_U1_3_0 hq; have h3:=P_U1_3_1 hq
    exact ⟨by dsimp [rightCells]; linarith,by dsimp [rightCells]; linarith,
      by dsimp [rightCells]; linarith,by dsimp [rightCells]; linarith⟩
  obtain ⟨i,hi,hc⟩ := cover (rightCells q) 1 hf hl hh
  have hi' : i=0 ∨ i=1 := by omega
  rcases hi' with rfl|rfl
  · exact Or.inl hc
  · exact Or.inr hc

end ArithmeticTopology.FixedSeamCover
#print axioms ArithmeticTopology.FixedSeamCover.left_cover
#print axioms ArithmeticTopology.FixedSeamCover.right_cover
