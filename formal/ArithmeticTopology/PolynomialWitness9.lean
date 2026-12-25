import ArithmeticTopology.PolynomialDiskChecker

/-! Exact original polynomial disk witness for order 9. -/
noncomputable section
open Set Metric Polynomial Finset
namespace ArithmeticTopology.PolynomialWitness9
open PolynomialDiskChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def coeffs : ℕ→ℤ
  | 0 => 8
  | 1 => 8
  | 2 => 6
  | 3 => -6
  | 4 => 1
  | _ => 0

def poly : ℤ[X] := integerPoly coeffs 5
def center : ℂ := ((3503887331/1000000000):ℂ)+((375242487/1000000000):ℂ)*Complex.I
def radius : ℝ := (1/10000000)
def a0 : ℂ := ((-58938962927907774860240393/250000000000000000000000000000000000):ℂ)+((-172337315926788782184306597/31250000000000000000000000000000000):ℂ)*Complex.I
def a1 : ℂ := ((-282161213057841125983588063/125000000000000000000000000):ℂ)+((1530217544831234258093296659/125000000000000000000000000):ℂ)*Complex.I
def higher : ℕ→ℂ
  | 0 => ((984284066734634397/62500000000000000):ℂ)+((2255830997256696591/250000000000000000):ℂ)*Complex.I
  | 1 => ((2003887331/250000000):ℂ)+((375242487/250000000):ℂ)*Complex.I
  | 2 => (1:ℂ)+(0:ℂ)*Complex.I
  | _ => 0


theorem exists_core_in_disk : ∃z∈ball center radius,z∈coreClosure 8 := by
  have hp : poly≠0 := by
    intro h
    have he := congrArg (fun q:ℤ[X]=>q.coeff 4) h
    norm_num [poly,integerPoly_coeff,coeffs] at he
  have hh : HeightBound 8 poly := by
    apply integerPoly_height (by norm_num)
    intro k hk
    interval_cases k <;> norm_num [coeffs]
  apply exists_core_point hp hh (a0:=a0) (a1:=a1) (N:=3) (a:=higher)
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

theorem exists_core_in_region : ∃z∈coreClosure 8,
    z.im^2<(2/5) ∧ (683/200)+(2/5)*z.im^2<z.re ∧ z.re<(18/5) := by
  obtain ⟨z,hz,hcore⟩ := exists_core_in_disk
  refine ⟨z,hcore,ball_mem_parabolic_strip hz (by norm_num) ?_ ?_ ?_⟩
  all_goals norm_num [center,radius,abs_div]

end ArithmeticTopology.PolynomialWitness9
#print axioms ArithmeticTopology.PolynomialWitness9.exists_core_in_disk
#print axioms ArithmeticTopology.PolynomialWitness9.exists_core_in_region
