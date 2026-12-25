import ArithmeticTopology.CentralWords
import ArithmeticTopology.ParameterPersistence

/-! Exact integer-word realization of the general pronic parabolic returns. -/
noncomputable section
namespace ArithmeticTopology.PronicParabolicWords
open CentralWords

def h (q : ℤ) := q*(q-1)
def b (q : ℤ) := (q-1)*(q-2)
def A (q : ℤ) (m : ℕ) : List ℤ := [2*q-1] ++ List.replicate (m-1) (-((q-1)^2))
def B (q : ℤ) (m : ℕ) : List ℤ :=
  [2*q-1] ++ List.replicate (m-2) (-((q-1)^2)) ++ [-((q-1)^2+1)]
def U (q : ℤ) (m ell : ℕ) : List ℤ := B q m ++ List.replicate ell (-b q)
def u (q : ℤ) (x : ℝ) (m : ℕ) := (run x (1,1) (B q m)).2-(b q:ℝ)/(x-1)^2
def c (q : ℤ) (x : ℝ) (m : ℕ) := (run x (1,1) (B q m)).1+(b q:ℝ)/(x-1)

/-- These are the actual jet iterates used by parameter persistence. -/
theorem run_is_jet (x : ℝ) (ds : List ℤ) (s : ℝ×ℝ) :
    run x s ds=InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep x (d:ℝ)) ds s := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [run,InvariantOrbits.run,ih]
    rfl

private theorem digit_bounds {q : ℤ} (hq : 3≤q) :
    |2*q-1|≤h q ∧ |-((q-1)^2)|≤h q ∧ |-((q-1)^2+1)|≤h q ∧ |-b q|≤h q := by
  dsimp [h,b]
  refine ⟨?_,?_,?_,?_⟩ <;> apply abs_le.mpr <;> constructor <;> nlinarith

theorem A_admissible {q : ℤ} (hq : 3≤q) (m : ℕ) : ∀d∈A q m,|d|≤h q := by
  intro d hd
  simp only [A,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at hd
  rcases hd with rfl|⟨_,rfl⟩
  · exact (digit_bounds hq).1
  · exact (digit_bounds hq).2.1

theorem B_admissible {q : ℤ} (hq : 3≤q) (m : ℕ) : ∀d∈B q m,|d|≤h q := by
  intro d hd
  simp only [B,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_replicate] at hd
  rcases hd with (rfl|⟨_,rfl⟩)|rfl
  · exact (digit_bounds hq).1
  · exact (digit_bounds hq).2.1
  · exact (digit_bounds hq).2.2.1

theorem U_admissible {q : ℤ} (hq : 3≤q) (m ell : ℕ) : ∀d∈U q m ell,|d|≤h q := by
  intro d hd
  simp only [U,List.mem_append,List.mem_replicate] at hd
  rcases hd with hd|⟨_,rfl⟩
  · exact B_admissible hq m d hd
  · exact (digit_bounds hq).2.2.2

/-- The small Jordan drift is reconstructed from the actual prefix B_m. -/
theorem c_formula (q : ℤ) (x : ℝ) (hx : x-1≠0) (m : ℕ) (hm : 2≤m) :
    c q x m=(q-x)*((q-x)*x^(m-1)-1)/(x-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold c B
  rw [run_append,run_append]
  simp only [run]
  rw [run_replicate x hx]
  simp only [step]
  simp only [show 2+k-2=k by omega,show 2+k-1=k+1 by omega,pow_succ]
  unfold b
  push_cast
  field_simp [hx]
  ring

/-- Both manuscript return coordinates follow from the exact iterate of
one constant integer digit. -/
theorem U_trace_formula (q : ℤ) (x : ℝ) (hx : x-1≠0) (m ell : ℕ) :
    (run x (1,1) (U q m ell)).2 =
      (b q:ℝ)/(x-1)^2+x^ell*(u q x m+(ell:ℝ)*c q x m) ∧
    (run x (1,1) (U q m ell)).1+(run x (1,1) (U q m ell)).2 =
      (2-x)*(b q:ℝ)/(x-1)^2+x^ell*(u q x m+((ell:ℝ)+1)*c q x m) := by
  rw [U,run_append,run_replicate x hx]
  dsimp [u,c]
  push_cast
  constructor
  · ring
  · field_simp [hx]
    ring

end ArithmeticTopology.PronicParabolicWords
#print axioms ArithmeticTopology.PronicParabolicWords.run_is_jet
#print axioms ArithmeticTopology.PronicParabolicWords.A_admissible
#print axioms ArithmeticTopology.PronicParabolicWords.B_admissible
#print axioms ArithmeticTopology.PronicParabolicWords.U_admissible
#print axioms ArithmeticTopology.PronicParabolicWords.c_formula
#print axioms ArithmeticTopology.PronicParabolicWords.U_trace_formula
