import ArithmeticTopology.PronicPhaseNormalization

/-! Exact actual-word trace formulas for both pronic outer-layer families.
Offsets are written as differences of natural repetition indices, so the
same formulas include the fixed offsets zero and minus one. -/
noncomputable section
namespace ArithmeticTopology.PronicOuterWords
open CentralWords PronicParabolicWords PronicPhaseNormalization

def W (q : ℤ) (m ell : ℕ) : List ℤ := U q m ell ++ [-(b q-1)]
def leftPhase (q : ℤ) (x : ℝ) (m : ℕ) := 1-2*phase q x m
def rightPhase (q : ℤ) (x : ℝ) (m : ℕ) := 2*phase q x (m+1)-1

theorem W_admissible {q : ℤ} (hq : 3≤q) (m ell : ℕ) :
    ∀d∈W q m ell, |d|≤h q := by
  intro d hd
  simp only [W,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with hd|rfl
  · exact U_admissible hq m ell d hd
  · dsimp [b,h]
    apply abs_le.mpr
    constructor <;> nlinarith

/-- Replacing the final repeated digit by the next integer shifts both
actual jet coordinates by minus one. -/
theorem W_replace (q : ℤ) (x : ℝ) (m ell : ℕ) :
    run x (1,1) (W q m ell) =
      ((run x (1,1) (U q m (ell+1))).1-1,
       (run x (1,1) (U q m (ell+1))).2-1) := by
  have hr : List.replicate (ell+1) (-b q) = List.replicate ell (-b q) ++ [-b q] := by
    rw [←List.replicate_append_replicate]
    rfl
  simp only [W,U,hr,List.append_assoc,run_append,run,step]
  push_cast
  apply Prod.ext <;> dsimp <;> ring

/-- The last variable left layer is the actual A_m word; it is included
explicitly instead of treating a negative repetition count as a word. -/
theorem A_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m : ℕ) (hm : 1≤m) :
    let s := leftPhase q x m
    (run x (1,1) (A q m)).2 = (b q:ℝ)/(x-1)^2-1+x*s/(x-1)
      +((q:ℝ)-x)/2*((1+s)/(x-1)^2+
        ((m:ℝ)-1-((m:ℝ)-1)*s)/(x-1)) ∧
    (run x (1,1) (A q m)).1+(run x (1,1) (A q m)).2 =
      (2-x)*(b q:ℝ)/(x-1)^2-2+x*s/(x-1)
      +((q:ℝ)-x)/2*((1+s)/(x-1)^2+
        ((m:ℝ)-2-(m:ℝ)*s)/(x-1)) := by
  simp only [A,run_append,run]
  rw [run_replicate x hx]
  dsimp only [step,leftPhase,phase]
  unfold b
  push_cast
  rw [Nat.cast_sub hm]
  push_cast
  constructor <;> field_simp [hx] <;> ring

/-- Both exact traces for the actual left outer word. -/
theorem W_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m ell : ℕ) (hm : 2≤m) :
    let s := leftPhase q x m
    let z := x^(ell+2)*s
    (run x (1,1) (W q m ell)).2 = (b q:ℝ)/(x-1)^2-1+z/(x-1)
      +((q:ℝ)-x)*x^(ell+1)/2*((1+s)/(x-1)^2+
        ((m:ℝ)-ell-2-((m:ℝ)+ell)*s)/(x-1)) ∧
    (run x (1,1) (W q m ell)).1+(run x (1,1) (W q m ell)).2 =
      (2-x)*(b q:ℝ)/(x-1)^2-2+z/(x-1)
      +((q:ℝ)-x)*x^(ell+1)/2*((1+s)/(x-1)^2+
        ((m:ℝ)-ell-3-((m:ℝ)+ell+1)*s)/(x-1)) := by
  obtain ⟨hV,hS⟩ := U_trace_formula q x hx m (ell+1)
  have hW := W_replace q x m ell
  rw [hW]
  dsimp only
  have hSS : (run x (1,1) (U q m (ell+1))).1-1+
      ((run x (1,1) (U q m (ell+1))).2-1) =
      (run x (1,1) (U q m (ell+1))).1+(run x (1,1) (U q m (ell+1))).2-2 := by ring
  constructor <;> first | rw [hSS,hS] | rw [hV]
  all_goals
    simp only [u_formula q x hx m hm,c_formula q x hx m hm,leftPhase,phase,
      Nat.cast_add,Nat.cast_one,pow_succ]
    unfold b
    push_cast
    field_simp [hx]
    ring

/-- Both exact traces for the actual right outer word. -/
theorem U_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m ell : ℕ) (hm : 1≤m) :
    let t := rightPhase q x m
    let z := x^(ell+1)*t
    (run x (1,1) (U q (m+1) ell)).2 = (b q:ℝ)/(x-1)^2-z/(x-1)
      +((q:ℝ)-x)*x^ell/2*((1-t)/(x-1)^2+
        ((m:ℝ)-ell+((m:ℝ)+ell)*t)/(x-1)) ∧
    (run x (1,1) (U q (m+1) ell)).1+(run x (1,1) (U q (m+1) ell)).2 =
      (2-x)*(b q:ℝ)/(x-1)^2-z/(x-1)
      +((q:ℝ)-x)*x^ell/2*((1-t)/(x-1)^2+
        ((m:ℝ)-ell-1+((m:ℝ)+ell+1)*t)/(x-1)) := by
  obtain ⟨hV,hS⟩ := U_trace_formula q x hx (m+1) ell
  dsimp only
  constructor <;> first | rw [hS] | rw [hV]
  all_goals
    simp only [u_formula q x hx (m+1) (by omega),c_formula q x hx (m+1) (by omega),
      rightPhase,phase,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    unfold b
    push_cast
    field_simp [hx]
    ring

end ArithmeticTopology.PronicOuterWords
#print axioms ArithmeticTopology.PronicOuterWords.W_admissible
#print axioms ArithmeticTopology.PronicOuterWords.W_replace
#print axioms ArithmeticTopology.PronicOuterWords.A_trace
#print axioms ArithmeticTopology.PronicOuterWords.W_trace
#print axioms ArithmeticTopology.PronicOuterWords.U_trace
