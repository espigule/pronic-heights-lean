import ArithmeticTopology.ParameterPersistence
import ArithmeticTopology.DoubleZeroPersistence
import ArithmeticTopology.WholePlaneGeometry
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section
open Set Polynomial
namespace ArithmeticTopology.FrameworkTraceLiteral

/-- The actual finite-word polynomial, with an arbitrary initial polynomial. -/
def wordFrom (p : ℝ[X]) : List ℤ → ℝ[X]
  | [] => p
  | d::ds => wordFrom (X*p-C (d:ℝ)) ds

def wordPolynomial (ds : List ℤ) : ℝ[X] := wordFrom 1 ds

theorem run_wordFrom (x : ℝ) (ds : List ℤ) (p : ℝ[X]) :
    InvariantOrbits.run (fun d:ℤ => InvariantOrbits.realStep x (d:ℝ)) ds
      (p.eval x,p.eval x+x*p.derivative.eval x) =
    ((wordFrom p ds).eval x,(wordFrom p ds).eval x+x*(wordFrom p ds).derivative.eval x) := by
  induction ds generalizing p with
  | nil => rfl
  | cons d ds ih =>
    simp only [InvariantOrbits.run,wordFrom]
    rw [show InvariantOrbits.realStep x (d:ℝ) (p.eval x,p.eval x+x*p.derivative.eval x) =
      ((X*p-C (d:ℝ)).eval x,(X*p-C (d:ℝ)).eval x+x*(X*p-C (d:ℝ)).derivative.eval x) by
        simp only [InvariantOrbits.realStep,eval_sub,eval_mul,eval_X,eval_C,
          derivative_sub,derivative_mul,derivative_X,derivative_C,eval_add,eval_one,eval_zero]
        congr 1; ring]
    exact ih _

theorem real_word_polynomial (x : ℝ) (ds : List ℤ) :
    InvariantOrbits.run (fun d:ℤ => InvariantOrbits.realStep x (d:ℝ)) ds (1,1) =
    ((wordPolynomial ds).eval x,
      (wordPolynomial ds).eval x+x*(wordPolynomial ds).derivative.eval x) := by
  simpa [wordPolynomial] using run_wordFrom x ds 1

theorem real_word_trace (x : ℝ) (hx : x≠0) (ds : List ℤ) :
    InvariantOrbits.run (StripInvariance.step x x) ds (1,2) =
    ((wordPolynomial ds).eval x+x*(wordPolynomial ds).derivative.eval x,
      2*(wordPolynomial ds).eval x+x*(wordPolynomial ds).derivative.eval x) := by
  have he := ParameterPersistence.run_real_jet_to_strip (fun d:ℤ=>d) x hx ds (1,1)
  rw [real_word_polynomial] at he
  simpa [ParameterPersistence.jetToStrip,two_mul,add_assoc,one_add_one_eq_two] using he.symm

theorem polynomial_double_root_interior {h : ℕ} (hh : 1≤h) {x : ℝ} (hx : 1<x)
    (hroom : x^2+2*x<2*(h:ℝ)+1)
    (ds : List {d:ℤ // |d|≤(h:ℤ)})
    (hp : (wordPolynomial (ds.map Subtype.val)).eval x=0)
    (hd : (wordPolynomial (ds.map Subtype.val)).derivative.eval x=0) :
    (x:ℂ)∈interior (coreClosure (h:ℤ)) := by
  have he : InvariantOrbits.run
      (fun d:{d:ℤ // |d|≤(h:ℤ)} => InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)=(0,0) := by
    rw [ParameterPersistence.run_map (F:=fun d:ℤ=>InvariantOrbits.realStep x (d:ℝ)) Subtype.val,real_word_polynomial,hp,hd]
    simp
  apply ParameterPersistence.real_jet_trace_entry_interior_core hx h hh hroom ds
  · rw [he]
    simp only [abs_zero]
    unfold StripInvariance.tau
    exact div_nonneg (by nlinarith [sq_nonneg x]) (by positivity)
  · rw [he]
    simp only [zero_add,abs_zero]
    unfold StripInvariance.sigma
    positivity

theorem integer_interior {h m : ℕ} (hm : 2≤m) (hmh : m^2≤h) :
    (m:ℂ)∈interior (coreClosure (h:ℤ)) := by
  have hh : 1≤h := by nlinarith
  have hmR : 2≤(m:ℝ) := by exact_mod_cast hm
  have hmZ : 2≤(m:ℤ) := by exact_mod_cast hm
  have hmhZ : (m:ℤ)^2≤(h:ℤ) := by exact_mod_cast hmh
  have hmhR : (m:ℝ)^2≤(h:ℝ) := by exact_mod_cast hmh
  let a : {d:ℤ // |d|≤(h:ℤ)} := ⟨2*(m:ℤ),by rw [abs_of_nonneg (by positivity)]; nlinarith⟩
  let b : {d:ℤ // |d|≤(h:ℤ)} := ⟨-(m:ℤ)^2,by simpa using hmhZ⟩
  have he : InvariantOrbits.run
      (fun d:{d:ℤ // |d|≤(h:ℤ)}=>InvariantOrbits.realStep (m:ℝ) (d.val:ℝ)) [a,b] (1,1)=(0,0) := by
    simp only [InvariantOrbits.run,InvariantOrbits.realStep,a,b,Int.cast_mul,
      Int.cast_ofNat,Int.cast_natCast,Int.cast_neg,Int.cast_pow]
    congr 1 <;> ring
  apply ParameterPersistence.real_jet_trace_entry_interior_core (x:=(m:ℝ))
    (by linarith) h hh (by nlinarith) [a,b]
  · rw [he]
    simp only [abs_zero]
    unfold StripInvariance.tau
    exact div_nonneg (by nlinarith) (by positivity)
  · rw [he]
    simp only [zero_add,abs_zero]
    unfold StripInvariance.sigma
    positivity

theorem real_interior_double_zero {h : ℕ} (hh : 1≤h) {x : ℝ} (hx : 1<x)
    (hi : (x:ℂ)∈interior (coreClosure (h:ℤ))) :
    x⁻¹∈DoubleZeroPersistence.doubleZeroParameters h := by
  apply DoubleZeroPersistence.active_subset_double_zero hh
  refine ⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ hx,?_⟩
  simpa using interior_subset hi

theorem annular_double_zero {h : ℕ} (hh : 1≤h) {r : ℝ}
    (hl : 1/Real.sqrt ((h:ℝ)+1)<r) (hu : r<1) :
    r∈DoubleZeroPersistence.doubleZeroParameters h := by
  have hH : 0<(h:ℝ)+1 := by positivity
  have hs : 0<Real.sqrt ((h:ℝ)+1) := Real.sqrt_pos.mpr hH
  have hr : 0<r := (div_pos zero_lt_one hs).trans hl
  have hprod : 1<r*Real.sqrt ((h:ℝ)+1) := (div_lt_iff₀ hs).mp hl
  have hsq := Real.sq_sqrt hH.le
  have hlo : ((h:ℝ)+1)⁻¹<r^2 := by
    rw [←one_div]
    apply (div_lt_iff₀ hH).mpr
    nlinarith [sq_nonneg (r*Real.sqrt ((h:ℝ)+1)-1)]
  have hhi : r^2<(h:ℝ)+1 := by nlinarith
  have hn : ‖(r:ℂ)‖=r := by simp [Real.norm_eq_abs,abs_of_pos hr]
  have hc : (r:ℂ)∈coreClosure (h:ℤ) := interior_subset
    (WholePlaneGeometry.annulus_mem_interior_core hh (by rwa [hn]) (by rwa [hn]))
  exact DoubleZeroPersistence.active_subset_double_zero hh
    ((DoubleZeroPersistence.active_iff_inner_core h r).mpr ⟨hr,hu,hc⟩)

end ArithmeticTopology.FrameworkTraceLiteral
#print axioms ArithmeticTopology.FrameworkTraceLiteral.run_wordFrom
#print axioms ArithmeticTopology.FrameworkTraceLiteral.real_word_polynomial
#print axioms ArithmeticTopology.FrameworkTraceLiteral.real_word_trace
#print axioms ArithmeticTopology.FrameworkTraceLiteral.polynomial_double_root_interior
#print axioms ArithmeticTopology.FrameworkTraceLiteral.integer_interior
#print axioms ArithmeticTopology.FrameworkTraceLiteral.real_interior_double_zero

#print axioms ArithmeticTopology.FrameworkTraceLiteral.annular_double_zero
