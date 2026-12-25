import ArithmeticTopology.PolynomialDiskChecker

/-! Exact original polynomial disk witness for order 5. -/
noncomputable section
open Set Metric Polynomial Finset
namespace ArithmeticTopology.PolynomialWitness5
open PolynomialDiskChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def coeffs : ℕ→ℤ
  | 0 => 4
  | 1 => 4
  | 2 => 4
  | 3 => 2
  | 4 => 2
  | 5 => -4
  | 6 => 1
  | _ => 0

def poly : ℤ[X] := integerPoly coeffs 7
def center : ℂ := ((645605467/250000000):ℂ)+((71913111/500000000):ℂ)*Complex.I
def radius : ℝ := (1/10000000)
def a0 : ℂ := ((31923272129983050483976652322230207717649791/3125000000000000000000000000000000000000000000000000):ℂ)+((-15501398918655289570916795988093460345913073/3906250000000000000000000000000000000000000000000000):ℂ)*Complex.I
def a1 : ℂ := ((-32278574495806757995744152137902122235528419/7812500000000000000000000000000000000000000):ℂ)+((340127705052369959441753069042946796154156013/15625000000000000000000000000000000000000000):ℂ)*Complex.I
def higher : ℕ→ℂ
  | 0 => ((893891653336845585449558207604612363/12500000000000000000000000000000000):ℂ)+((13422908221908265326220221628333377/312500000000000000000000000000000):ℂ)*Complex.I
  | 1 => ((306137230259670922894567531/3125000000000000000000000):ℂ)+((180795577643559663556231917/6250000000000000000000000):ℂ)*Complex.I
  | 2 => ((500748134728472421/10000000000000000):ℂ)+((103325937331733511/12500000000000000):ℂ)*Complex.I
  | 3 => ((1436816401/125000000):ℂ)+((215739333/250000000):ℂ)*Complex.I
  | 4 => (1:ℂ)+(0:ℂ)*Complex.I
  | _ => 0


theorem exists_core_in_disk : ∃z∈ball center radius,z∈coreClosure 4 := by
  have hp : poly≠0 := by
    intro h
    have he := congrArg (fun q:ℤ[X]=>q.coeff 6) h
    norm_num [poly,integerPoly_coeff,coeffs] at he
  have hh : HeightBound 4 poly := by
    apply integerPoly_height (by norm_num)
    intro k hk
    interval_cases k <;> norm_num [coeffs]
  apply exists_core_point hp hh (a0:=a0) (a1:=a1) (N:=5) (a:=higher)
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

theorem exists_core_in_region : ∃z∈coreClosure 4,
    z.im^2<(2/25) ∧ (2551/1000)+(33/50)*z.im^2<z.re ∧ z.re<(131/50) := by
  obtain ⟨z,hz,hcore⟩ := exists_core_in_disk
  refine ⟨z,hcore,ball_mem_parabolic_strip hz (by norm_num) ?_ ?_ ?_⟩
  all_goals norm_num [center,radius,abs_div]

end ArithmeticTopology.PolynomialWitness5
#print axioms ArithmeticTopology.PolynomialWitness5.exists_core_in_disk
#print axioms ArithmeticTopology.PolynomialWitness5.exists_core_in_region
