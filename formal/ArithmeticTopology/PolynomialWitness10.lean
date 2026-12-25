import ArithmeticTopology.PolynomialDiskChecker

/-! Exact original polynomial disk witness for order 10. -/
noncomputable section
open Set Metric Polynomial Finset
namespace ArithmeticTopology.PolynomialWitness10
open PolynomialDiskChecker
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def coeffs : ℕ→ℤ
  | 0 => 8
  | 1 => 9
  | 2 => 6
  | 3 => 7
  | 4 => 6
  | 5 => -6
  | 6 => 1
  | _ => 0

def poly : ℤ[X] := integerPoly coeffs 7
def center : ℂ := ((706471017/200000000):ℂ)+((16440951/500000000):ℂ)*Complex.I
def radius : ℝ := (1/10000000)
def a0 : ℂ := ((-134372480062540439953708383606410882971062739/1000000000000000000000000000000000000000000000000000000):ℂ)+((297108989938207411771877365224322260152509941/50000000000000000000000000000000000000000000000000000):ℂ)*Complex.I
def a1 : ℂ := ((-9713379071325170573995932149827660304986809/20000000000000000000000000000000000000000000):ℂ)+((3617170479982962372082384474757517762272126673/250000000000000000000000000000000000000000000):ℂ)*Complex.I
def higher : ℕ→ℂ
  | 0 => ((43926545252397828041846776569729084123/200000000000000000000000000000000000):ℂ)+((110764981220208715784876879200901121/5000000000000000000000000000000000):ℂ)*Complex.I
  | 1 => ((2244617970644455802291578021/10000000000000000000000000):ℂ)+((286687202383708798311541521/25000000000000000000000000):ℂ)*Complex.I
  | 2 => ((17435223171138658863/200000000000000000):ℂ)+((24980595520251501/10000000000000000):ℂ)*Complex.I
  | 3 => ((1519413051/100000000):ℂ)+((49322853/250000000):ℂ)*Complex.I
  | 4 => (1:ℂ)+(0:ℂ)*Complex.I
  | _ => 0


theorem exists_core_in_disk : ∃z∈ball center radius,z∈coreClosure 9 := by
  have hp : poly≠0 := by
    intro h
    have he := congrArg (fun q:ℤ[X]=>q.coeff 6) h
    norm_num [poly,integerPoly_coeff,coeffs] at he
  have hh : HeightBound 9 poly := by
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

theorem exists_core_in_region : ∃z∈coreClosure 9,
    z.im^2<(3/100) ∧ (7057/2000)+(14/25)*z.im^2<z.re ∧ z.re<(73/20) := by
  obtain ⟨z,hz,hcore⟩ := exists_core_in_disk
  refine ⟨z,hcore,ball_mem_parabolic_strip hz (by norm_num) ?_ ?_ ?_⟩
  all_goals norm_num [center,radius,abs_div]

end ArithmeticTopology.PolynomialWitness10
#print axioms ArithmeticTopology.PolynomialWitness10.exists_core_in_disk
#print axioms ArithmeticTopology.PolynomialWitness10.exists_core_in_region
