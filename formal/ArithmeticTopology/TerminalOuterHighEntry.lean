import ArithmeticTopology.TerminalEntry

/-! The high outer phase has an actual one-step height-six entry. -/
noncomputable section
namespace ArithmeticTopology.TerminalOuterHighEntry
open CentralWords TerminalWedge TerminalRenewal

def aWord (M : ℕ) : List ℤ := [5] ++ List.replicate (M-1) (-4)

/-- Every digit of the first outer word belongs to the height-six alphabet. -/
theorem aWord_admissible (M : ℕ) : Admissible (aWord M) := by
  intro d hd
  simp only [aWord,List.mem_append,List.mem_singleton] at hd
  rcases hd with rfl | hd
  · norm_num
  · have he := List.eq_of_mem_replicate hd
    subst d
    norm_num

/-- The actual first outer word ends one unit below the base word in both coordinates. -/
theorem aWord_formula (x : ℝ) (hx : x-1 ≠ 0) (M : ℕ) (hM : 2 ≤ M) :
    run x (1,1) (aWord M) =
      (centerP x+qOffset x M-1,radiusV x+sOffset x M-1) := by
  have hm : M-1 = (M-2)+1 := by omega
  have hrep : List.replicate (M-1) (-4:ℤ) = List.replicate (M-2) (-4) ++ [-4] := by
    rw [hm,← List.replicate_append_replicate]
    rfl
  let s := run x (1,1) ([5] ++ List.replicate (M-2) (-4))
  have hb := baseWord_formula x hx M hM
  change run x (1,1) (([5] ++ List.replicate (M-2) (-4)) ++ [-5]) = _ at hb
  rw [run_append] at hb
  change step x s (-5) = (-2/(x-1)+qOffset x M,2/(x-1)^2+sOffset x M) at hb
  have hp := congrArg Prod.fst hb
  have hv := congrArg Prod.snd hb
  rw [aWord,hrep,← List.append_assoc,run_append]
  change step x s (-4) = _
  apply Prod.ext <;> dsimp [step,centerP,radiusV] at hp hv ⊢ <;> norm_num at hp hv ⊢ <;> linarith

private theorem sum_offset_upper {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (hal : 1/5 ≤ aParam x M) (hau : aParam x M ≤ 1/2)
    (ha : aParam x M < x/5) : qOffset x M+sOffset x M < 99/100 := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have hdu : delta x ≤ 1/1000 := by dsimp [delta]; linarith
  have ha0 : 0 ≤ aParam x M := by linarith
  have hmain : x*(1-2*aParam x M)/(x-1) < 19/20 := by
    apply (div_lt_iff₀ hr0).mpr
    have hm := mul_le_mul_of_nonneg_left hal hx.le
    nlinarith
  have he := TerminalEntry.scale_error_small hl hr hM ha
  have he0 : 0 ≤ (M:ℝ)*delta x/(x-1) := by positivity
  have heterm : (M:ℝ)*delta x*aParam x M/(x-1) < 1/2000 := by
    have hm := mul_le_mul_of_nonneg_left hau he0
    have hid : (M:ℝ)*delta x*aParam x M/(x-1) =
        ((M:ℝ)*delta x/(x-1))*aParam x M := by ring
    rw [hid]
    nlinarith
  have hsmall : delta x*(1-aParam x M)/(x-1)^2 ≤ 1/1000 := by
    have han : 0 ≤ 1-aParam x M := by linarith
    have hnum : 0 ≤ delta x*(1-aParam x M) := mul_nonneg hd.le han
    have hnumu : delta x*(1-aParam x M) ≤ delta x := by nlinarith
    have hden : 1 ≤ (x-1)^2 := by nlinarith
    exact (div_le_self hnum hden).trans (hnumu.trans hdu)
  have hpos : 0 < delta x/(x-1) := div_pos hd hr0
  have hid : qOffset x M+sOffset x M = x*(1-2*aParam x M)/(x-1)
      +(M:ℝ)*delta x*aParam x M/(x-1)-delta x/(x-1)
      +delta x*(1-aParam x M)/(x-1)^2 := by
    dsimp [qOffset,sOffset]
    ring
  rw [hid]
  linarith

/-- For the high outer phase, one of the two explicit legal suffixes -6 and -5
sends the actual first outer word into the closed moving rectangle. -/
theorem outer_high_entry {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (hal : 1/5 ≤ aParam x M) (hau : aParam x M ≤ 1/2)
    (ha : aParam x M < x/5)
    (hc : upperLevel x < sOffset x M+2*qOffset x M) :
    ∃ ds : List ℤ, Admissible ds ∧ rectangle x (run x (1,1) ds) := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have hdu : delta x ≤ 1/1000 := by dsimp [delta]; linarith
  have hq : qOffset x M < 0 := by
    apply div_neg_of_neg_of_pos _ hr0
    exact mul_neg_of_pos_of_neg hd (by linarith)
  have hB : 1/2 ≤ radiusV x := by
    rw [radiusV,le_div_iff₀ (sq_pos_of_pos hr0)]
    nlinarith
  have hU : x*crossingLevel x ≤ upperLevel x := by
    have hL : crossingLevel x*x^2 = 2*x-4-2*radiusV x := by
      dsimp [crossingLevel]
      field_simp [hx.ne']
    have hU : upperLevel x*x^2 = 2*x-3 := by
      dsimp [upperLevel]
      field_simp [hx.ne']
    apply (mul_le_mul_right (sq_pos_of_pos hx)).mp
    have hp : (2*x-1)*(x-3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hb := mul_le_mul_of_nonneg_left hB hx.le
    have he := congrArg (fun y : ℝ => x*y) hL
    nlinarith
  let t := qOffset x M+sOffset x M
  have htlo : x*crossingLevel x ≤ t := by dsimp [t]; linarith
  have htupper : x*t ≤ 2*x-3 := by
    have ht := sum_offset_upper hl hr hM hal hau ha
    have hm := mul_lt_mul_of_pos_left ht hx
    dsimp [t]
    nlinarith
  let P := centerP x+4-x+x*qOffset x M
  let V := radiusV x+4-2*x+x*t
  have hPformula : P = delta x*(x*aParam x M-2)/(x-1) := by
    dsimp [P,centerP,qOffset,delta]
    field_simp [hr0.ne']
    ring
  have hPbounds : -(1:ℝ)/100 ≤ P ∧ P ≤ 0 := by
    rw [hPformula]
    constructor
    · apply (le_div_iff₀ hr0).mpr
      have ha0 : 0 ≤ aParam x M := by linarith
      have hp : 0 ≤ delta x*(x*aParam x M) := by positivity
      nlinarith
    · apply div_nonpos_of_nonpos_of_nonneg _ hr0.le
      have hp := mul_le_mul_of_nonneg_left hau hx.le
      exact mul_nonpos_of_nonneg_of_nonpos hd.le (by nlinarith)
  have hA : 3/2 ≤ 3/(x-1) := by
    apply (le_div_iff₀ hr0).mpr
    linarith
  have hVlo : -radiusV x ≤ V := by
    have hm := mul_le_mul_of_nonneg_left htlo hx.le
    have he : x*(x*crossingLevel x) = 2*x-4-2*radiusV x := by
      dsimp [crossingLevel]
      field_simp [hx.ne']
      ring
    dsimp [V]
    linarith
  have hVhi : V ≤ radiusV x+1 := by dsimp [V]; linarith
  have hformula6 : run x (1,1) (aWord M ++ [-6]) = (P,V) := by
    rw [run_append,aWord_formula x hr0.ne' M (by omega)]
    apply Prod.ext <;> dsimp [run,step,P,V,t,centerP,radiusV]
      <;> norm_num <;> field_simp [hr0.ne'] <;> ring
  have hformula5 : run x (1,1) (aWord M ++ [-5]) = (P-1,V-1) := by
    rw [run_append,aWord_formula x hr0.ne' M (by omega)]
    apply Prod.ext <;> dsimp [run,step,P,V,t,centerP,radiusV]
      <;> norm_num <;> field_simp [hr0.ne'] <;> ring
  have hadm (d : ℤ) (hd : d = -6 ∨ d = -5) : Admissible (aWord M ++ [d]) := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact aWord_admissible M e he
    · have he' : e = d := List.mem_singleton.mp he
      subst e
      rcases hd with rfl | rfl <;> norm_num
  by_cases hv : V ≤ radiusV x
  · refine ⟨aWord M ++ [-6],hadm (-6) (Or.inl rfl),?_⟩
    rw [hformula6]
    dsimp [rectangle]
    constructor <;> rw [abs_le]
    · constructor
      · linarith only [hA,hPbounds.1]
      · exact hPbounds.2.trans (div_nonneg (by norm_num) hr0.le)
    · exact ⟨hVlo,hv⟩
  · refine ⟨aWord M ++ [-5],hadm (-5) (Or.inr rfl),?_⟩
    rw [hformula5]
    dsimp [rectangle]
    constructor <;> rw [abs_le]
    · constructor
      · linarith only [hA,hPbounds.1]
      · exact (sub_le_self P (by norm_num : (0:ℝ) ≤ 1)).trans
          (hPbounds.2.trans (div_nonneg (by norm_num) hr0.le))
    · constructor <;> linarith only [hVlo,hVhi,hB,hv]

end ArithmeticTopology.TerminalOuterHighEntry
#print axioms ArithmeticTopology.TerminalOuterHighEntry.aWord_admissible
#print axioms ArithmeticTopology.TerminalOuterHighEntry.aWord_formula
#print axioms ArithmeticTopology.TerminalOuterHighEntry.outer_high_entry
