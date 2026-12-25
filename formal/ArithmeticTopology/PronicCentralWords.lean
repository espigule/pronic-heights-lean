import ArithmeticTopology.PronicPhaseNormalization

/-! Exact actual-word formulas for the central hierarchy at every pronic
height. The two return offsets are proved at all natural scales. -/
noncomputable section
namespace ArithmeticTopology.PronicCentralWords
open CentralWords PronicParabolicWords PronicPhaseNormalization

def delta (q : ℤ) (x : ℝ) := (q:ℝ)-x
def T (q : ℤ) (x : ℝ) (m : ℕ) := x^m*(2*phase q x m-1)
def g (x : ℝ) (ell : ℕ) := (x+1)/((x-1)*x^(ell+1))

def PState (q : ℤ) (x : ℝ) (m : ℕ) : ℝ×ℝ :=
  ((-(b q:ℝ)+x*phase q x m*(phase q x m-1))/(x-1),
   ((b q:ℝ)+phase q x m*x*(1-phase q x m))/(x-1)^2
     -(phase q x m)^2*x/(x-1)
     -(x-(m:ℝ)*delta q x)*T q x m/(x-1))

def RBase (q : ℤ) (m ell : ℕ) : List ℤ :=
  B q m ++ List.replicate ell (-b q) ++ [-(b q-1),-h q,-q]
    ++ List.replicate (m-ell-2) (h q)

def RState (q : ℤ) (x : ℝ) (m ell : ℕ) : ℝ×ℝ :=
  (((h q:ℝ)+x^2*phase q x m*(phase q x m-1))/(x-1)
      -delta q x*phase q x m*g x ell,
   -(h q:ℝ)/(x-1)^2+x^2*phase q x m*(phase q x m-1)*(2*x-3)/(x-1)^2
     -x^2*T q x m/(x-1)+2*x*phase q x m*g x ell
     +delta q x*(((m:ℝ)-1)*x*T q x m/(x-1)
       +phase q x m*g x ell*((ell:ℝ)+1-m+x/(x-1)-x/(x+1))))

private theorem B_formula (q : ℤ) (x : ℝ) (hx : x-1≠0) (m : ℕ) (hm : 2≤m) :
    run x (1,1) (B q m) =
      (-(b q:ℝ)/(x-1)+delta q x*(phase q x m-1)/(x-1),
       (b q:ℝ)/(x-1)^2+1+((q:ℝ)-1)/(x-1)^2-2*x*phase q x m/(x-1)
         -delta q x*phase q x m/(x-1)^2
         +((m:ℝ)-1)*delta q x*phase q x m/(x-1)) := by
  have hc := c_formula q x hx m hm
  have hu := u_formula q x hx m hm
  dsimp [c] at hc
  dsimp [u] at hu
  change (run x (1,1) (B q m)).1+(b q:ℝ)/(x-1)=
    delta q x*(phase q x m-1)/(x-1) at hc
  apply Prod.ext <;> dsimp
  · calc
      (run x (1,1) (B q m)).1 =
        delta q x*(phase q x m-1)/(x-1)-(b q:ℝ)/(x-1) := eq_sub_of_add_eq hc
      _ = _ := by ring
  · dsimp [delta]
    calc
      (run x (1,1) (B q m)).2 =
        (1+((q:ℝ)-1)/(x-1)^2-2*x*phase q x m/(x-1)
          -((q:ℝ)-x)*phase q x m/(x-1)^2
          +((m:ℝ)-1)*((q:ℝ)-x)*phase q x m/(x-1))+(b q:ℝ)/(x-1)^2 := eq_add_of_sub_eq hu
      _ = _ := by ring

theorem P_formula (q : ℤ) (x : ℝ) (hx : x-1≠0) (m : ℕ) (hm : 2≤m) :
    run x (1,1) (U q m m)=PState q x m := by
  rw [U,run_append,B_formula q x hx m hm,run_replicate x hx]
  have hp : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
  apply Prod.ext <;> dsimp [PState,T,phase,delta]
    <;> rw [hp] <;> field_simp [hx] <;> ring

private theorem R_formula_zero (q : ℤ) (x : ℝ) (hx : x-1≠0) (hx0 : x≠0)
    (hxp : x+1≠0) (n : ℕ) :
    run x (1,1) (RBase q (n+2) 0)=RState q x (n+2) 0 := by
  simp only [RBase,run_append]
  rw [B_formula q x hx (n+2) (by omega),run_replicate x hx]
  simp only [run,step]
  rw [run_replicate x hx]
  apply Prod.ext <;> dsimp [RState,T,g,phase,delta,b,h]
    <;> push_cast
    <;> simp only [show n+2-1=n+1 by omega,show n+2-0-2=n by omega,
      pow_add,pow_zero,pow_one,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
      Nat.cast_ofNat,zero_mul,one_mul,zero_add]
    <;> field_simp [hx,hx0,hxp] <;> ring

private theorem R_formula_one (q : ℤ) (x : ℝ) (hx : x-1≠0) (hx0 : x≠0)
    (hxp : x+1≠0) (n : ℕ) :
    run x (1,1) (RBase q (n+3) 1)=RState q x (n+3) 1 := by
  simp only [RBase,run_append]
  rw [B_formula q x hx (n+3) (by omega),run_replicate x hx]
  simp only [run,step]
  rw [run_replicate x hx]
  apply Prod.ext <;> dsimp [RState,T,g,phase,delta,b,h]
    <;> push_cast
    <;> simp only [show n+3-1=n+2 by omega,show n+3-1-2=n by omega,
      pow_add,pow_zero,pow_one,Nat.cast_add,Nat.cast_zero,Nat.cast_one,
      Nat.cast_ofNat,zero_mul,one_mul,zero_add]
    <;> field_simp [hx,hx0,hxp] <;> ring

theorem R_formula (q : ℤ) (x : ℝ) (hx : x-1≠0) (hx0 : x≠0)
    (hxp : x+1≠0) (m ell : ℕ) (hm : 3≤m) (hell : ell=0 ∨ ell=1) :
    run x (1,1) (RBase q m ell)=RState q x m ell := by
  rcases hell with rfl | rfl
  · have he : m=(m-2)+2 := by omega
    rw [he]
    exact R_formula_zero q x hx hx0 hxp (m-2)
  · have he : m=(m-3)+3 := by omega
    rw [he]
    exact R_formula_one q x hx hx0 hxp (m-3)

end ArithmeticTopology.PronicCentralWords
#print axioms ArithmeticTopology.PronicCentralWords.P_formula
#print axioms ArithmeticTopology.PronicCentralWords.R_formula
