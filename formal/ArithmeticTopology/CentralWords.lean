import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-! Genuine digit-word formulas for the central height-six families. -/
noncomputable section
namespace ArithmeticTopology.CentralWords

def step (x : ℝ) (s : ℝ × ℝ) (d : ℤ) : ℝ × ℝ :=
  (x * s.1 - d, x * s.2 + x * s.1 - d)

def run (x : ℝ) (s : ℝ × ℝ) : List ℤ → ℝ × ℝ
  | [] => s
  | d :: ds => run x (step x s d) ds

theorem run_append (x : ℝ) (s : ℝ × ℝ) (a b : List ℤ) :
    run x s (a ++ b) = run x (run x s a) b := by
  induction a generalizing s with
  | nil => rfl
  | cons d ds ih => simpa only [List.cons_append, run] using ih (step x s d)

/-- Exact Jordan formula, derived from the actual digit iteration. -/
theorem run_replicate (x : ℝ) (hx : x - 1 ≠ 0) (s : ℝ × ℝ) (d : ℤ) (k : ℕ) :
    run x s (List.replicate k d) =
      ((d : ℝ)/(x-1) + x^k * (s.1 - d/(x-1)),
       -(d : ℝ)/(x-1)^2 + x^k * (s.2 + d/(x-1)^2 + (k : ℝ)*(s.1-d/(x-1)))) := by
  induction k generalizing s with
  | zero => simp [run]; ring
  | succ k ih =>
      rw [List.replicate_succ, run, ih]
      simp only [step, Nat.cast_add, Nat.cast_one, pow_succ]
      apply Prod.ext <;> dsimp <;> field_simp [hx] <;> ring

def baseWord (M : ℕ) : List ℤ := [5] ++ List.replicate (M-2) (-4) ++ [-5]
def pWord (M : ℕ) : List ℤ := baseWord M ++ List.replicate M (-2)
def rWord (M ell : ℕ) : List ℤ :=
  baseWord M ++ List.replicate ell (-2) ++ [-1,-6,-3] ++ List.replicate (M-ell-2) 6
def bridgeWord (M : ℕ) : List ℤ :=
  baseWord M ++ List.replicate (M-1) (-2) ++ [-1,-6]

def delta (x : ℝ) := 3-x
def aParam (x : ℝ) (M : ℕ) := delta x * x^(M-1)
def tParam (x : ℝ) (M : ℕ) := x^M * (2*aParam x M-1)
def qOffset (x : ℝ) (M : ℕ) := delta x * (aParam x M-1)/(x-1)
def sOffset (x : ℝ) (M : ℕ) :=
  x*(1-2*aParam x M)/(x-1) + ((M:ℝ)-1)*delta x*aParam x M/(x-1)
    + delta x*(1-aParam x M)/(x-1)^2

theorem baseWord_formula (x : ℝ) (hx : x-1 ≠ 0) (M : ℕ) (hM : 2 ≤ M) :
    run x (1,1) (baseWord M) =
      (-2/(x-1)+qOffset x M, 2/(x-1)^2+sOffset x M) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hM
  simp only [baseWord, run_append, run, List.nil_append]
  rw [run_replicate x hx]
  simp only [run, step]
  simp [qOffset, sOffset, aParam, delta, Nat.add_sub_cancel_left,
    show 2+n-2=n by omega, show 2+n-1=n+1 by omega, pow_succ, Nat.cast_add]
  constructor <;> field_simp [hx] <;> ring

/-- Closed forms in the manuscript's a,T coordinates. -/
def pState (x : ℝ) (M : ℕ) : ℝ × ℝ :=
  ((-2+x*aParam x M*(aParam x M-1))/(x-1),
   (2+aParam x M*x*(1-aParam x M))/(x-1)^2
     -(aParam x M)^2*x/(x-1)-(x-(M:ℝ)*delta x)*tParam x M/(x-1))

def gParam (x : ℝ) (ell : ℕ) := (x+1)/((x-1)*x^(ell+1))
def rState (x : ℝ) (M ell : ℕ) : ℝ × ℝ :=
  ((6+x^2*aParam x M*(aParam x M-1))/(x-1)-delta x*aParam x M*gParam x ell,
   -6/(x-1)^2+x^2*aParam x M*(aParam x M-1)*(2*x-3)/(x-1)^2
     -x^2*tParam x M/(x-1)+2*x*aParam x M*gParam x ell
     +delta x*(((M:ℝ)-1)*x*tParam x M/(x-1)
       +aParam x M*gParam x ell*((ell:ℝ)+1-M+x/(x-1)-x/(x+1))))
def bridgeState (x : ℝ) (M : ℕ) : ℝ × ℝ :=
  (x*(pState x M).1-x+6, x*((pState x M).2+(pState x M).1)-2*x+6)

theorem pWord_formula (x : ℝ) (hx : x-1 ≠ 0) (M : ℕ) (hM : 2 ≤ M) :
    run x (1,1) (pWord M) = pState x M := by
  rw [pWord, run_append, baseWord_formula x hx M hM, run_replicate x hx]
  have hp : x^M = x^(M-1)*x := by
    rw [← pow_succ]; congr 1; omega
  apply Prod.ext <;> dsimp [pState, qOffset, sOffset, aParam, tParam, delta]
    <;> rw [hp] <;> field_simp [hx] <;> ring

/-- The last -2 digit may be replaced by -1,-6 with the stated affine effect. -/
theorem bridge_replace (x : ℝ) (s : ℝ × ℝ) :
    run x s [-1,-6] =
      (x*(step x s (-2)).1-x+6,
       x*((step x s (-2)).2+(step x s (-2)).1)-2*x+6) := by
  apply Prod.ext <;> dsimp [run, step] <;> norm_num <;> ring

theorem bridgeWord_formula (x : ℝ) (hx : x-1 ≠ 0) (M : ℕ) (hM : 2 ≤ M) :
    run x (1,1) (bridgeWord M) = bridgeState x M := by
  have hm : M = (M-1)+1 := by omega
  have hr : List.replicate M (-2:ℤ) = List.replicate (M-1) (-2) ++ [-2] := by
    conv_lhs => rw [hm, ← List.replicate_append_replicate]
    rfl
  have hp := pWord_formula x hx M hM
  simp only [pWord, run_append, hr, run] at hp
  simp only [bridgeWord, run_append]
  rw [bridge_replace, hp]
  rfl

theorem rWord_formula_zero (x : ℝ) (hx : x-1 ≠ 0) (hx0 : x ≠ 0)
    (hxp : x+1 ≠ 0) (n : ℕ) :
    run x (1,1) (rWord (n+2) 0) = rState x (n+2) 0 := by
  simp only [rWord, run_append]
  rw [baseWord_formula x hx (n+2) (by omega)]
  rw [run_replicate x hx]
  simp only [run, step]
  rw [run_replicate x hx]
  apply Prod.ext <;> dsimp [rState, qOffset, sOffset, aParam, tParam, gParam, delta]
    <;> simp only [show n+2-1=n+1 by omega, show n+2-0-2=n by omega,
      pow_add, pow_zero, pow_one, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, one_mul, zero_add]
    <;> field_simp [hx, hx0, hxp] <;> ring

theorem rWord_formula_one (x : ℝ) (hx : x-1 ≠ 0) (hx0 : x ≠ 0)
    (hxp : x+1 ≠ 0) (n : ℕ) :
    run x (1,1) (rWord (n+3) 1) = rState x (n+3) 1 := by
  simp only [rWord, run_append]
  rw [baseWord_formula x hx (n+3) (by omega)]
  rw [run_replicate x hx]
  simp only [run, step]
  rw [run_replicate x hx]
  apply Prod.ext <;> dsimp [rState, qOffset, sOffset, aParam, tParam, gParam, delta]
    <;> simp only [show n+3-1=n+2 by omega, show n+3-1-2=n by omega,
      pow_add, pow_zero, pow_one, Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, zero_mul, one_mul, zero_add]
    <;> field_simp [hx, hx0, hxp] <;> ring

/-- Both R families, with the true word lengths and no finite sampling of M. -/
theorem rWord_formula (x : ℝ) (hx : x-1 ≠ 0) (hx0 : x ≠ 0)
    (hxp : x+1 ≠ 0) (M ell : ℕ) (hM : 3 ≤ M) (hell : ell=0 ∨ ell=1) :
    run x (1,1) (rWord M ell) = rState x M ell := by
  rcases hell with rfl | rfl
  · have hm : M = (M-2)+2 := by omega
    rw [hm]
    exact rWord_formula_zero x hx hx0 hxp (M-2)
  · have hm : M = (M-3)+3 := by omega
    rw [hm]
    exact rWord_formula_one x hx hx0 hxp (M-3)

def Admissible (ds : List ℤ) : Prop := ∀ d ∈ ds, -6 ≤ d ∧ d ≤ 6

theorem baseWord_admissible (M : ℕ) : Admissible (baseWord M) := by
  norm_num [Admissible, baseWord, List.mem_replicate]
  intro d hd
  omega

theorem pWord_admissible (M : ℕ) : Admissible (pWord M) := by
  norm_num [Admissible, pWord, baseWord, List.mem_replicate]
  intro d hd
  omega

theorem rWord_admissible (M ell : ℕ) : Admissible (rWord M ell) := by
  norm_num [Admissible, rWord, baseWord, List.mem_replicate]
  intro d hd
  omega

theorem bridgeWord_admissible (M : ℕ) : Admissible (bridgeWord M) := by
  norm_num [Admissible, bridgeWord, baseWord, List.mem_replicate]
  intro d hd
  omega

/-- Exact binding for all four families on the entire parameter range of the
central certificate.  In particular the finite-scale formulas are not defined
by an arbitrary surrogate state: each is the result of a genuine allowed word. -/
theorem central_words_formula (x : ℝ) (hx : 1 < x) (M : ℕ) (hM : 17 ≤ M) :
    run x (1,1) (pWord M) = pState x M ∧
    run x (1,1) (rWord M 0) = rState x M 0 ∧
    run x (1,1) (rWord M 1) = rState x M 1 ∧
    run x (1,1) (bridgeWord M) = bridgeState x M := by
  have hx1 : x-1 ≠ 0 := ne_of_gt (by linarith)
  have hx0 : x ≠ 0 := ne_of_gt (by linarith)
  have hxp : x+1 ≠ 0 := ne_of_gt (by linarith)
  exact ⟨pWord_formula x hx1 M (by omega),
    rWord_formula x hx1 hx0 hxp M 0 (by omega) (Or.inl rfl),
    rWord_formula x hx1 hx0 hxp M 1 (by omega) (Or.inr rfl),
    bridgeWord_formula x hx1 M (by omega)⟩

end ArithmeticTopology.CentralWords

#print axioms ArithmeticTopology.CentralWords.run_append
#print axioms ArithmeticTopology.CentralWords.run_replicate
#print axioms ArithmeticTopology.CentralWords.baseWord_formula
#print axioms ArithmeticTopology.CentralWords.pWord_formula
#print axioms ArithmeticTopology.CentralWords.bridge_replace
#print axioms ArithmeticTopology.CentralWords.bridgeWord_formula
#print axioms ArithmeticTopology.CentralWords.rWord_formula_zero
#print axioms ArithmeticTopology.CentralWords.rWord_formula_one
#print axioms ArithmeticTopology.CentralWords.rWord_formula
#print axioms ArithmeticTopology.CentralWords.baseWord_admissible
#print axioms ArithmeticTopology.CentralWords.pWord_admissible
#print axioms ArithmeticTopology.CentralWords.rWord_admissible
#print axioms ArithmeticTopology.CentralWords.bridgeWord_admissible
#print axioms ArithmeticTopology.CentralWords.central_words_formula
