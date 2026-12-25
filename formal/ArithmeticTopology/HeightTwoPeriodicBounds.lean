import ArithmeticTopology.HeightTwoReferenceSeries

noncomputable section
namespace ArithmeticTopology.HeightTwoPeriodicBounds
open HeightTwoDeviationBounds HeightTwoReferenceSeries

def beta (n : ℕ) : ℝ := if n%3=0 then 0 else 1

private theorem beta_bound (m n : ℕ) : |beta (m+n)|≤1 := by
  unfold beta
  split_ifs <;> norm_num

private theorem beta_period (m n : ℕ) : beta (m+(3+n))=beta (m+n) := by
  have he : (m+(3+n))%3=(m+n)%3 := by omega
  simp [beta,he]

/-- Every phase of the periodic upper tail has the same maximal value bound. -/
theorem beta_value_bound {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (m : ℕ) :
    value (fun k=>beta (m+k)) r≤(1+r)/D r := by
  have sh := shift_value hr0 hr1 (beta_bound m) 3
  have sp : value (fun k=>beta (m+(3+k))) r=value (fun k=>beta (m+k)) r := by
    congr 1
    funext k
    exact beta_period m k
  rw [sp] at sh
  norm_num [Finset.sum_range_succ] at sh
  have r3 : r^3<1 := pow_lt_one₀ hr0 hr1 (by norm_num)
  have d0 : 0<D r := by dsimp [D]; linarith
  have hs : value (fun k=>beta (m+k)) r=
      (beta m+beta (m+1)*r+beta (m+2)*r^2)/D r := by
    apply (eq_div_iff (ne_of_gt d0)).2
    dsimp [D]
    nlinarith [sh]
  rw [hs]
  apply (div_le_div_iff_of_pos_right d0).2
  have hm : m%3<3 := Nat.mod_lt m (by norm_num)
  have r2 : r^2≤r := by nlinarith
  interval_cases he : m%3
  · have h1 : (m+1)%3≠0 := by omega
    have h2 : (m+2)%3≠0 := by omega
    simp [beta,he,h1,h2]
    linarith
  · have h1 : (m+1)%3≠0 := by omega
    have h2 : (m+2)%3=0 := by omega
    simp [beta,he,h1,h2]
  · have h1 : (m+1)%3=0 := by omega
    have h2 : (m+2)%3≠0 := by omega
    simp [beta,he,h1,h2]
    exact r2

/-- Above the four initial positions, the legal coefficient deficit is periodic. -/
theorem reference_periodic_deficit {n : ℕ} (hn : 4≤n) :
    2-reference n=beta n := by
  unfold reference beta
  simp only [show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,ite_false]
  split_ifs <;> norm_num

/-- The periodic tail beginning at the second position is smaller than r. -/
theorem second_tail_bound {r : ℝ} (hl : 1359/2500≤r) (hr : r<6/11)
    (hg : 0<G r) (m : ℕ) : r^2*value (fun k=>beta (m+k)) r<r := by
  have hb := interval_bounds hl hr hg
  have r0 : 0<r := by linarith [hb.1]
  have d0 : 0<D r := by linarith [hb.2.2.2.1]
  have hh := mul_le_mul_of_nonneg_left (beta_value_bound r0.le hb.2.1 m) (sq_nonneg r)
  have hh2 : r^2*((1+r)/D r)<r := by
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ d0).2
    have hhg : 0<r*G r := mul_pos r0 hg
    dsimp [D,G] at hhg ⊢
    nlinarith [hhg]
  exact hh.trans_lt hh2

end ArithmeticTopology.HeightTwoPeriodicBounds
#print axioms ArithmeticTopology.HeightTwoPeriodicBounds.beta_value_bound
#print axioms ArithmeticTopology.HeightTwoPeriodicBounds.reference_periodic_deficit
#print axioms ArithmeticTopology.HeightTwoPeriodicBounds.second_tail_bound
