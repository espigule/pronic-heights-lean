import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Quadratic equations and their genuine quartic reciprocal equations. -/
noncomputable section
namespace ArithmeticTopology.ReciprocalCurveDegree
open MvPolynomial
abbrev Bivariate := MvPolynomial (Fin 2) ℝ

def quadratic (c a b d e f : ℝ) : Bivariate :=
  C c + C a * X 0 + C b * X 1 + C d * X 0 ^ 2 +
    C e * (X 0 * X 1) + C f * X 1 ^ 2

def radial : Bivariate := X 0 ^ 2 + X 1 ^ 2

def reciprocal (c a b d e f : ℝ) : Bivariate :=
  C c * radial ^ 2 + C a * (X 0 * radial) + C (-b) * (X 1 * radial) +
    C d * X 0 ^ 2 + C (-e) * (X 0 * X 1) + C f * X 1 ^ 2

private theorem add_bound {p q : Bivariate} {n : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ n) : (p+q).totalDegree ≤ n :=
  (totalDegree_add p q).trans (max_le hp hq)
private theorem mul_bound {p q : Bivariate} {n m : ℕ}
    (hp : p.totalDegree ≤ n) (hq : q.totalDegree ≤ m) : (p*q).totalDegree ≤ n+m :=
  (totalDegree_mul p q).trans (Nat.add_le_add hp hq)
private theorem scalar_bound (c : ℝ) {p : Bivariate} {n : ℕ}
    (hp : p.totalDegree ≤ n) : (C c * p).totalDegree ≤ n := by
  simpa using mul_bound (n := 0) (by simp : (C c : Bivariate).totalDegree ≤ 0) hp
private theorem sq_X (i : Fin 2) : (X i ^ 2 : Bivariate).totalDegree ≤ 2 := by simp
private theorem xy_bound : ((X 0 : Bivariate)*X 1).totalDegree ≤ 2 := by
  simpa using mul_bound (n:=1) (m:=1) (by simp : (X 0 : Bivariate).totalDegree ≤ 1)
    (by simp : (X 1 : Bivariate).totalDegree ≤ 1)

theorem quadratic_degree (c a b d e f : ℝ) : (quadratic c a b d e f).totalDegree ≤ 2 := by
  unfold quadratic
  apply add_bound
  · apply add_bound
    · apply add_bound
      · apply add_bound
        · apply add_bound
          · simp
          · exact scalar_bound a (by simp)
        · exact scalar_bound b (by simp)
      · exact scalar_bound d (sq_X 0)
    · exact scalar_bound e xy_bound
  · exact scalar_bound f (sq_X 1)

theorem radial_degree : radial.totalDegree ≤ 2 := add_bound (sq_X 0) (sq_X 1)

theorem reciprocal_degree (c a b d e f : ℝ) : (reciprocal c a b d e f).totalDegree ≤ 4 := by
  have hs : (radial ^ 2).totalDegree ≤ 4 :=
    (totalDegree_pow radial 2).trans (Nat.mul_le_mul_left 2 radial_degree)
  have hxr (i : Fin 2) : ((X i : Bivariate)*radial).totalDegree ≤ 4 :=
    (mul_bound (by simp : (X i : Bivariate).totalDegree ≤ 1) radial_degree).trans (by norm_num)
  unfold reciprocal
  apply add_bound
  · apply add_bound
    · apply add_bound
      · apply add_bound
        · exact add_bound (scalar_bound c hs) (scalar_bound a (hxr 0))
        · exact scalar_bound (-b) (hxr 1)
      · exact (scalar_bound d (sq_X 0)).trans (by norm_num)
    · exact (scalar_bound (-e) xy_bound).trans (by norm_num)
  · exact (scalar_bound f (sq_X 1)).trans (by norm_num)

theorem reciprocal_nonzero {c a b d e f : ℝ}
    (h : ¬ (c=0 ∧ a=0 ∧ b=0 ∧ d=0 ∧ e=0 ∧ f=0)) :
    reciprocal c a b d e f ≠ 0 := by
  intro hz
  have h10 := congrArg (eval ![(1:ℝ),0]) hz
  have hm10 := congrArg (eval ![(-1:ℝ),0]) hz
  have h20 := congrArg (eval ![(2:ℝ),0]) hz
  have h01 := congrArg (eval ![(0:ℝ),1]) hz
  have h0m1 := congrArg (eval ![(0:ℝ),-1]) hz
  have h11 := congrArg (eval ![(1:ℝ),1]) hz
  norm_num [reciprocal, radial] at h10 hm10 h20 h01 h0m1 h11
  exact h ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem quadratic_nonzero {c a b d e f : ℝ}
    (h : ¬ (c=0 ∧ a=0 ∧ b=0 ∧ d=0 ∧ e=0 ∧ f=0)) :
    quadratic c a b d e f ≠ 0 := by
  intro hz
  have h00 := congrArg (eval ![(0:ℝ),0]) hz
  have h10 := congrArg (eval ![(1:ℝ),0]) hz
  have hm10 := congrArg (eval ![(-1:ℝ),0]) hz
  have h01 := congrArg (eval ![(0:ℝ),1]) hz
  have h0m1 := congrArg (eval ![(0:ℝ),-1]) hz
  have h11 := congrArg (eval ![(1:ℝ),1]) hz
  norm_num [quadratic] at h00 h10 hm10 h01 h0m1 h11
  exact h ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem reciprocal_evaluation (c a b d e f u v : ℝ)
    (hn : u^2+v^2 ≠ 0) :
    eval ![u,v] (reciprocal c a b d e f) =
      (u^2+v^2)^2 * eval ![u/(u^2+v^2),-v/(u^2+v^2)] (quadratic c a b d e f) := by
  simp only [reciprocal,quadratic,radial,map_add,map_mul,map_pow,eval_C,eval_X,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
  field_simp
  ring

theorem reciprocal_zero_iff (c a b d e f u v : ℝ) (hn : u^2+v^2 ≠ 0) :
    eval ![u,v] (reciprocal c a b d e f) = 0 ↔
      eval ![u/(u^2+v^2),-v/(u^2+v^2)] (quadratic c a b d e f) = 0 := by
  rw [reciprocal_evaluation c a b d e f u v hn]
  exact mul_eq_zero.trans (or_iff_right (pow_ne_zero 2 hn))

/-- The reciprocal coordinate is the actual complex inversion, not a surrogate map. -/
theorem complex_reciprocal_zero_iff (c a b d e f : ℝ) {z : ℂ} (hz : z ≠ 0) :
    eval ![z.re,z.im] (reciprocal c a b d e f) = 0 ↔
      eval ![z⁻¹.re,z⁻¹.im] (quadratic c a b d e f) = 0 := by
  have hn : z.re^2+z.im^2 ≠ 0 := by
    simpa only [Complex.normSq_apply, pow_two] using (mt Complex.normSq_eq_zero.mp hz)
  simpa only [Complex.inv_re,Complex.inv_im,Complex.normSq_apply,pow_two] using
    reciprocal_zero_iff c a b d e f z.re z.im hn

end ArithmeticTopology.ReciprocalCurveDegree
#print axioms ArithmeticTopology.ReciprocalCurveDegree.reciprocal_zero_iff
#print axioms ArithmeticTopology.ReciprocalCurveDegree.reciprocal_nonzero
