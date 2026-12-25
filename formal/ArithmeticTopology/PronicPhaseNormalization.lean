import ArithmeticTopology.PronicParabolicWords

/-! Closed forms and exact-centre cancellation for actual pronic words. -/
noncomputable section
namespace ArithmeticTopology.PronicPhaseNormalization
open CentralWords PronicParabolicWords

def phase (q : ℤ) (x : ℝ) (m : ℕ) := (q-x)*x^(m-1)

/-- Exact actual-prefix displacement, including its scale-dependent term. -/
theorem u_formula (q : ℤ) (x : ℝ) (hx : x-1≠0) (m : ℕ) (hm : 2≤m) :
    u q x m=1+((q:ℝ)-1)/(x-1)^2-2*x*phase q x m/(x-1)
      -((q:ℝ)-x)*phase q x m/(x-1)^2
      +((m:ℝ)-1)*((q:ℝ)-x)*phase q x m/(x-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold u B
  rw [run_append,run_append]
  simp only [run]
  rw [run_replicate x hx]
  simp only [step,phase]
  simp only [show 2+k-2=k by omega,show 2+k-1=k+1 by omega,pow_succ]
  unfold b
  push_cast
  field_simp [hx]
  ring

/-- At the exact centre, the two Jordan offsets lose their scale dependence. -/
theorem centered_offsets (q : ℤ) (x : ℝ) (hx : x-1≠0) (m : ℕ) (hm : 2≤m)
    (hp : phase q x m=1/2) :
    u q x m+(m:ℝ)*c q x m=((q:ℝ)-x)*(2-x)/(2*(x-1)^2) ∧
    u q x m+((m:ℝ)+1)*c q x m=((q:ℝ)-x)*(3-2*x)/(2*(x-1)^2) := by
  have hu := u_formula q x hx m hm
  rw [hp] at hu
  have hc : c q x m=((q:ℝ)-x)*(1/2-1)/(x-1) := by
    rw [c_formula q x hx m hm]
    change ((q:ℝ)-x)*(phase q x m-1)/(x-1)=_
    rw [hp]
  simp only [hu,hc]
  constructor <;> field_simp [hx] <;> ring

/-- The scale cancels completely in the two exact-centre traces. -/
theorem center_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m : ℕ) (hm : 2≤m)
    (hp : phase q x m=1/2) :
    (run x (1,1) (U q m m)).2 = (4*(b q:ℝ)-x^2+2*x)/(4*(x-1)^2) ∧
    (run x (1,1) (U q m m)).1+(run x (1,1) (U q m m)).2 =
      (4*(b q:ℝ)*(2-x)+x*(3-2*x))/(4*(x-1)^2) := by
  obtain ⟨hV,hS⟩ := U_trace_formula q x hx m m
  obtain ⟨hu,hc⟩ := centered_offsets q x hx m hm hp
  rw [hu] at hV
  rw [hc] at hS
  have hpow : x^m*((q:ℝ)-x)=x/2 := by
    have he : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
    dsimp [phase] at hp
    rw [he]
    calc
      _ = x*(((q:ℝ)-x)*x^(m-1)) := by ring
      _ = x/2 := by rw [hp]; ring
  have hmV : x^m*(((q:ℝ)-x)*(2-x)/(2*(x-1)^2)) =
      (x/2)*(2-x)/(2*(x-1)^2) := by rw [mul_div_assoc,←mul_assoc,hpow]; ring
  have hmS : x^m*(((q:ℝ)-x)*(3-2*x)/(2*(x-1)^2)) =
      (x/2)*(3-2*x)/(2*(x-1)^2) := by rw [mul_div_assoc,←mul_assoc,hpow]; ring
  constructor
  · rw [hV,hmV]
    field_simp [hx]
    ring
  · rw [hS,hmS]
    field_simp [hx]
    ring

end ArithmeticTopology.PronicPhaseNormalization
#print axioms ArithmeticTopology.PronicPhaseNormalization.u_formula
#print axioms ArithmeticTopology.PronicPhaseNormalization.centered_offsets
#print axioms ArithmeticTopology.PronicPhaseNormalization.center_trace
