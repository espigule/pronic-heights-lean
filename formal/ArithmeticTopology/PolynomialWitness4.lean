import ArithmeticTopology.PolynomialDiskChecker

/-! Exact original polynomial disk witness for order 4. -/
noncomputable section
open Set Metric Polynomial Finset
namespace ArithmeticTopology.PolynomialWitness4
open PolynomialDiskChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def coeffs : ℕ→ℤ
  | 0 => 3
  | 1 => 3
  | 2 => 3
  | 3 => 2
  | 4 => 2
  | 5 => 0
  | 6 => -3
  | 7 => 1
  | _ => 0

def poly : ℤ[X] := integerPoly coeffs 8
def center : ℂ := ((1114438679/500000000):ℂ)+((3576117/31250000):ℂ)*Complex.I
def radius : ℝ := (1/10000000)
def a0 : ℂ := ((-54252715472073779796577729030560953646073770309649049/7812500000000000000000000000000000000000000000000000000000000):ℂ)+((2364480102758697655071851049093015592891650486328323/488281250000000000000000000000000000000000000000000000000000):ℂ)*Complex.I
def a1 : ℂ := ((-89041221005150780043844805927366714225665985343422121/15625000000000000000000000000000000000000000000000000):ℂ)+((12989064223608501546704715044832769710605291731855071/488281250000000000000000000000000000000000000000000):ℂ)*Complex.I
def higher : ℕ→ℂ
  | 0 => ((3361258118038281712457790039107766077239695939/31250000000000000000000000000000000000000000):ℂ)+((145140482862831972101811458856747673650434397/1953125000000000000000000000000000000000000):ℂ)*Complex.I
  | 1 => ((2635729382359178024665558402871604711/12500000000000000000000000000000000):ℂ)+((14766551113275336557077927586664357/195312500000000000000000000000000):ℂ)*Complex.I
  | 2 => ((4087955684727874113229066417/25000000000000000000000000):ℂ)+((57320076169154700994187241/1562500000000000000000000):ℂ)*Complex.I
  | 3 => ((15982745260876189797/250000000000000000):ℂ)+((67600098714018303/7812500000000000):ℂ)*Complex.I
  | 4 => ((6301070753/500000000):ℂ)+((25032819/31250000):ℂ)*Complex.I
  | 5 => (1:ℂ)+(0:ℂ)*Complex.I
  | _ => 0


theorem exists_core_in_disk : ∃z∈ball center radius,z∈coreClosure 3 := by
  have hp : poly≠0 := by
    intro h
    have he := congrArg (fun q:ℤ[X]=>q.coeff 7) h
    norm_num [poly,integerPoly_coeff,coeffs] at he
  have hh : HeightBound 3 poly := by
    apply integerPoly_height (by norm_num)
    intro k hk
    interval_cases k <;> norm_num [coeffs]
  apply exists_core_point hp hh (a0:=a0) (a1:=a1) (N:=6) (a:=higher)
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

theorem exists_core_in_region : ∃z∈coreClosure 3,
    z.im^2<(1/20) ∧ (2209/1000)+(9/10)*z.im^2<z.re ∧ z.re<(23/10) := by
  obtain ⟨z,hz,hcore⟩ := exists_core_in_disk
  refine ⟨z,hcore,ball_mem_parabolic_strip hz (by norm_num) ?_ ?_ ?_⟩
  all_goals norm_num [center,radius,abs_div]

end ArithmeticTopology.PolynomialWitness4
#print axioms ArithmeticTopology.PolynomialWitness4.exists_core_in_disk
#print axioms ArithmeticTopology.PolynomialWitness4.exists_core_in_region
