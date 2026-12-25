import ArithmeticTopology.PolynomialDiskChecker

/-! Exact original polynomial disk witness for order 6. -/
noncomputable section
open Set Metric Polynomial Finset
namespace ArithmeticTopology.PolynomialWitness6
open PolynomialDiskChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def coeffs : ℕ→ℤ
  | 0 => 4
  | 1 => 5
  | 2 => 1
  | 3 => 5
  | 4 => -5
  | 5 => 1
  | _ => 0

def poly : ℤ[X] := integerPoly coeffs 6
def center : ℂ := ((2862693283/1000000000):ℂ)+((22738229/250000000):ℂ)*Complex.I
def radius : ℝ := (1/10000000)
def a0 : ℂ := ((377138109247283904493140890733069363/1000000000000000000000000000000000000000000000):ℂ)+((-520741972941509926609941305184713671/250000000000000000000000000000000000000000000):ℂ)*Complex.I
def a1 : ℂ := ((-98209394518293394385108076652328847/200000000000000000000000000000000000):ℂ)+((73976568131691016137370241033226631/12500000000000000000000000000000000):ℂ)*Complex.I
def higher : ℕ→ℂ
  | 0 => ((3222582600939772083174577643/100000000000000000000000000):ℂ)+((202384025804224330106445319/25000000000000000000000000):ℂ)*Complex.I
  | 1 => ((2961353833604415033/100000000000000000):ℂ)+((42354346425615807/12500000000000000):ℂ)*Complex.I
  | 2 => ((1862693283/200000000):ℂ)+((22738229/50000000):ℂ)*Complex.I
  | 3 => (1:ℂ)+(0:ℂ)*Complex.I
  | _ => 0


theorem exists_core_in_disk : ∃z∈ball center radius,z∈coreClosure 5 := by
  have hp : poly≠0 := by
    intro h
    have he := congrArg (fun q:ℤ[X]=>q.coeff 5) h
    norm_num [poly,integerPoly_coeff,coeffs] at he
  have hh : HeightBound 5 poly := by
    apply integerPoly_height (by norm_num)
    intro k hk
    interval_cases k <;> norm_num [coeffs]
  apply exists_core_point hp hh (a0:=a0) (a1:=a1) (N:=4) (a:=higher)
    (by norm_num [radius]) (by norm_num [radius,center,abs_div])
  · intro w
    norm_num [poly,integerPoly,coeffs,center,a0,a1,higher,Finset.sum_range_succ,
      Polynomial.eval₂_add,Polynomial.eval₂_monomial]
    ring_nf
    norm_num [Complex.I_pow_eq_pow_mod]
    ring_nf
    norm_num [Complex.I_sq,Complex.I_pow_three]
    ring
  · norm_num [l1,lin,a0,a1,higher,radius,Finset.sum_range_succ,abs_div]

theorem exists_core_in_region : ∃z∈coreClosure 5,
    z.im^2<(1/2) ∧ (71/25)+(9/20)*z.im^2<z.re ∧ z.re<(16/5) := by
  obtain ⟨z,hz,hcore⟩ := exists_core_in_disk
  refine ⟨z,hcore,ball_mem_parabolic_strip hz (by norm_num) ?_ ?_ ?_⟩
  all_goals norm_num [center,radius,abs_div]

end ArithmeticTopology.PolynomialWitness6
#print axioms ArithmeticTopology.PolynomialWitness6.exists_core_in_disk
#print axioms ArithmeticTopology.PolynomialWitness6.exists_core_in_region
