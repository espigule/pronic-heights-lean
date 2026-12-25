import ArithmeticTopology.FiniteScaleBounds
import ArithmeticTopology.FiniteScaleAux

/-!
# Actual all-scale central entry at height six

This module closes the finite-scale bridge. Every state is the iteration of
an admissible integer word. The finite-scale approximation is proved from
exact rational-function certificates, and the full eighteen-cell table is
used on the selected parameter cell. There is no assumed approximation
bound in the final entry theorem.
-/
noncomputable section
namespace ArithmeticTopology.FiniteScale
open CertificateInstances CentralWords FiniteScaleBounds FiniteScaleAux

def familyWord : Family → ℕ → List ℤ
  | .p, M => pWord M
  | .r0, M => rWord M 0
  | .r1, M => rWord M 1
  | .bridge, M => bridgeWord M

def actualBase (x : ℝ) (M : ℕ) (f : Family) : ℝ × ℝ :=
  run x (1,1) (familyWord f M)

theorem familyWord_admissible (f : Family) (M : ℕ) : Admissible (familyWord f M) := by
  cases f with
  | p => exact pWord_admissible M
  | bridge => exact bridgeWord_admissible M
  | r0 => exact rWord_admissible M 0
  | r1 => exact rWord_admissible M 1

/-- The error certificates are attached to genuine integer-word states. -/
theorem actualBase_formula (x : ℝ) (M : ℕ) (f : Family) (hx : 1 < x) (hM : 17 ≤ M) :
    actualBase x M f = closedState f x (aParam x M) (tParam x M) M := by
  have h := central_words_formula x hx M hM
  cases f with
  | p => simpa [actualBase, familyWord, closedState, pClosed, pState, delta] using h.1
  | r0 => simpa [actualBase, familyWord, closedState, rClosed, rState, gParam, delta] using h.2.1
  | r1 => simpa [actualBase, familyWord, closedState, rClosed, rState, gParam, delta] using h.2.2.1
  | bridge => simpa [actualBase, familyWord, closedState, pClosed, pState, bridgeState, delta]
      using h.2.2.2

/-- Uniform approximation of each ACTUAL base word, with no error premise.
The phase hypotheses imply the thin normalized box used by the polynomial
certificates, for every M≥17. -/
theorem actualBase_error (x : ℝ) (M : ℕ) (f : Family)
    (hM : 17 ≤ M) (hxl : (2999:ℝ)/1000 ≤ x) (hxu : x < 3)
    (hTl : -(4:ℝ)/5 ≤ tParam x M) (hTu : tParam x M ≤ 0) :
    |(actualBase x M f).1 - ((familyState f).eval (tParam x M)).1| ≤
      (10*(M:ℝ)+100)*delta x ∧
    |(actualBase x M f).2 - ((familyState f).eval (tParam x M)).2| ≤
      (10*(M:ℝ)+100)*delta x := by
  obtain ⟨hd, hdu, _hal, _hau, he0, heu, _hD⟩ :=
    physical_parameter_bounds x M hM hxl hxu hTl hTu
  let z := delta x
  let w := 3*(1/2-aParam x M)/z
  let v := -(5/4)*(tParam x M)
  let k := (M:ℝ)-17
  have hz0 : 0 ≤ z := hd.le
  have hz1 : z ≤ 1/1000 := hdu
  have hw0 : 0 ≤ w := div_nonneg (mul_nonneg (by norm_num) he0) hd.le
  have hw1 : w ≤ 1 := by
    apply (div_le_iff₀ hd).mpr
    dsimp [z]
    linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 1 := by dsimp [v]; linarith
  have hMc : (17:ℝ) ≤ M := by exact_mod_cast hM
  have hk : 0 ≤ k := by dsimp [k]; linarith
  have hx' : 3-z = x := by dsimp [z,delta]; ring
  have ha' : 1/2-z*w/3 = aParam x M := by
    dsimp [w]
    field_simp [ne_of_gt hd]
    ring
  have hT' : -4*v/5 = tParam x M := by dsimp [v]; ring
  have hM' : 17+k = (M:ℝ) := by dsimp [k]; ring
  have hmargin : (270+10*k)*z = (10*(M:ℝ)+100)*delta x := by dsimp [k,z]; ring
  have h := normalized_base_error f z w v k hz0 hz1 hw0 hw1 hv0 hv1 hk
  dsimp only [normalizedState, normalizedLimit] at h
  rw [hx', ha', hT', hM', hmargin] at h
  rw [actualBase_formula x M f (by linarith) hM]
  exact h

/-- The relaxed all-scale constant suffices for the existing strict margins. -/
theorem error_growth (k : ℕ) :
    (12960*(17+(k:ℝ))+131000)*100 <
      2*((2999:ℝ)/1000)^(16+k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
      have hstep : (12960*(17+((k+1:ℕ):ℝ))+131000)*100 ≤
          ((2999:ℝ)/1000)*((12960*(17+(k:ℝ))+131000)*100) := by
        push_cast
        nlinarith
      calc
        (12960*(17+((k+1:ℕ):ℝ))+131000)*100 ≤
            ((2999:ℝ)/1000)*((12960*(17+(k:ℝ))+131000)*100) := hstep
        _ < ((2999:ℝ)/1000)*(2*((2999:ℝ)/1000)^(16+k)) :=
          mul_lt_mul_of_pos_left ih (by norm_num)
        _ = 2*((2999:ℝ)/1000)^(16+(k+1)) := by
          rw [show 16+(k+1)=(16+k)+1 by omega,pow_succ]
          ring

theorem error_scale_bound (M : ℕ) (hM : 17 ≤ M) :
    (12960*(M:ℝ)+131000)/(2*((2999:ℝ)/1000)^(M-1)) < 1/100 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
  have hp : 0 < 2*((2999:ℝ)/1000)^(17+k-1) := by positivity
  apply (div_lt_iff₀ hp).mpr
  have h := error_growth k
  rw [show 17+k-1=16+k by omega]
  push_cast
  linarith

theorem actual_error_small (x : ℝ) (M : ℕ)
    (hM : 17 ≤ M) (hxl : (2999:ℝ)/1000 ≤ x) (hxu : x < 3)
    (hTl : -(4:ℝ)/5 ≤ tParam x M) (hTu : tParam x M ≤ 0) :
    (12960*(M:ℝ)+131000)*delta x < 1/100 := by
  have h := physical_parameter_bounds x M hM hxl hxu hTl hTu
  have hm : 0 ≤ 12960*(M:ℝ)+131000 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h.2.2.2.2.2.2 hm
  have hbound := error_scale_bound M hM
  calc
    (12960*(M:ℝ)+131000)*delta x ≤
        (12960*(M:ℝ)+131000)*(1/(2*((2999:ℝ)/1000)^(M-1))) := hmul
    _ = (12960*(M:ℝ)+131000)/(2*((2999:ℝ)/1000)^(M-1)) := by ring
    _ < 1/100 := hbound

/-- Complete actual central entry: every admissible physical phase chooses
one of the eighteen certified suffixes, and a genuine bounded-digit word
lands strictly in the fixed return rectangle. No approximation premise occurs. -/
theorem actual_central18_entry (x : ℝ) (M : ℕ)
    (hM : 17 ≤ M) (hxl : (2999:ℝ)/1000 ≤ x) (hxu : x < 3)
    (hTl : -(4:ℝ)/5 ≤ tParam x M) (hTu : tParam x M ≤ 0) :
    ∃ c ∈ centralCells,
      Admissible (familyWord c.family M ++ c.word) ∧
      |(run x (1,1) (familyWord c.family M ++ c.word)).1| < 3/2 ∧
      |(run x (1,1) (familyWord c.family M ++ c.word)).2| < 1/2 := by
  obtain ⟨c,hc,hcl,hcu⟩ := centralCells_cover (tParam x M) hTl hTu
  have hcert := checkCell_sound c (tParam x M)
    ((List.all_eq_true.mp centralCells_accepted) c hc) hcl hcu
  have hbase := actualBase_error x M c.family hM hxl hxu hTl hTu
  have herr := central_suffix_error x M (tParam x M) (actualBase x M c.family)
    c hc (by linarith) hxu.le hcl hcu hbase.1 hbase.2
  have hsmall := actual_error_small x M hM hxl hxu hTl hTu
  have hp := abs_sub_abs_le_abs_sub
    (run x (actualBase x M c.family) c.word).1
    (runReal ((familyState c.family).eval (tParam x M)) c.word).1
  have hv := abs_sub_abs_le_abs_sub
    (run x (actualBase x M c.family) c.word).2
    (runReal ((familyState c.family).eval (tParam x M)) c.word).2
  refine ⟨c,hc,?_,?_,?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact familyWord_admissible c.family M d hd
    · exact hcert.1 d hd
  · rw [run_append]
    change |(run x (actualBase x M c.family) c.word).1| < 3/2
    linarith [herr.1,hcert.2.2.1]
  · rw [run_append]
    change |(run x (actualBase x M c.family) c.word).2| < 1/2
    linarith [herr.2,hcert.2.2.2]

/-- The actual landing also lies in the manuscript's moving rectangle. -/
theorem actual_central18_moving_entry (x : ℝ) (M : ℕ)
    (hM : 17 ≤ M) (hxl : (2999:ℝ)/1000 ≤ x) (hxu : x < 3)
    (hTl : -(4:ℝ)/5 ≤ tParam x M) (hTu : tParam x M ≤ 0) :
    ∃ ds : List ℤ, Admissible ds ∧
      |(run x (1,1) ds).1| < 3/(x-1) ∧
      |(run x (1,1) ds).2| < 2/(x-1)^2 := by
  obtain ⟨c,_hc,ha,hp,hv⟩ := actual_central18_entry x M hM hxl hxu hTl hTu
  have hr : 0 < x-1 := by linarith
  have hp' : (3/2:ℝ) ≤ 3/(x-1) := by
    apply (le_div_iff₀ hr).mpr
    linarith
  have hv' : (1/2:ℝ) ≤ 2/(x-1)^2 := by
    apply (le_div_iff₀ (pow_pos hr 2)).mpr
    nlinarith
  exact ⟨familyWord c.family M ++ c.word,ha,lt_of_lt_of_le hp hp',lt_of_lt_of_le hv hv'⟩

end ArithmeticTopology.FiniteScale

#print axioms ArithmeticTopology.FiniteScale.familyWord_admissible
#print axioms ArithmeticTopology.FiniteScale.actualBase_formula
#print axioms ArithmeticTopology.FiniteScale.actualBase_error
#print axioms ArithmeticTopology.FiniteScale.error_growth
#print axioms ArithmeticTopology.FiniteScale.error_scale_bound
#print axioms ArithmeticTopology.FiniteScale.actual_error_small
#print axioms ArithmeticTopology.FiniteScale.actual_central18_entry
#print axioms ArithmeticTopology.FiniteScale.actual_central18_moving_entry
