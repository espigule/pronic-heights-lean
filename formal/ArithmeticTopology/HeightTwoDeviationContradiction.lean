import ArithmeticTopology.HeightTwoPeriodicBounds
import ArithmeticTopology.HeightTwoTailComparison

noncomputable section
namespace ArithmeticTopology.HeightTwoDeviationContradiction
open HeightTwoDeviationBounds HeightTwoReferenceSeries HeightTwoPeriodicBounds HeightTwoTailComparison
open scoped BigOperators
set_option maxHeartbeats 1800000

def referenceInt (n : ℕ) : ℤ :=
  if n=0 then 1 else if n=1 then -2 else if n=2 then -1 else if n=3 then 1
  else if n%3=0 then 2 else 1

theorem referenceInt_cast (n : ℕ) : (referenceInt n:ℝ)=reference n := by
  unfold referenceInt reference
  split_ifs <;> norm_num

private theorem ref_bound n : |referenceInt n|≤2 := by
  unfold referenceInt
  split_ifs <;> norm_num

private theorem ref_ge_one {n : ℕ} (hn : 3≤n) : 1≤referenceInt n := by
  unfold referenceInt
  split_ifs <;> omega

private theorem value_mono {r M L : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {a b : ℕ→ℝ} (ha : ∀n,|a n|≤M) (hb : ∀n,|b n|≤L) (hab : ∀n,a n≤b n) :
    value a r≤value b r := by
  exact (bounded_summable hr0 hr1 ha).tsum_le_tsum
    (fun n=>mul_le_mul_of_nonneg_right (hab n) (pow_nonneg hr0 n)) (bounded_summable hr0 hr1 hb)

/-- No legal integer tail beginning with a nonzero deviation can satisfy the two
exact identities forced by a double zero of the original series. -/
theorem no_deviation {r : ℝ} (hl : 1359/2500≤r) (hr : r<6/11) (hg : 0<G r)
    {a : ℕ→ℤ} (ha : ∀n,|a n|≤2) {N : ℕ} (hN : 1≤N)
    (hne : a N≠referenceInt N)
    (hv : value (fun k=>((a (N+k)-referenceInt (N+k):ℤ):ℝ)) r= -G r*(G r/r^N)/D r)
    (hd : HeightTwoReferenceSeries.deriv (fun k=>((a (N+k)-referenceInt (N+k):ℤ):ℝ)) r=
      (G r/r^N)*(A r+(N:ℝ)*G r/(r*D r))) : False := by
  let c : ℕ→ℝ := fun k=>((a (N+k)-referenceInt (N+k):ℤ):ℝ)
  let w := G r/r^N
  have hb := interval_bounds hl hr hg
  have r0 : 0<r := by linarith [hb.1]
  have r1 : r<1 := hb.2.1
  have d0 : 0<D r := by linarith [hb.2.2.2.1]
  have w0 : 0<w := div_pos hg (pow_pos r0 N)
  have cb k : |c k|≤4 := by
    dsimp [c]
    rw [←Int.cast_abs]
    exact_mod_cast (le_trans (abs_sub (a (N+k)) (referenceInt (N+k))) (by linarith [ha (N+k),ref_bound (N+k)]))
  have clo k : -4≤c k := (abs_le.mp (cb k)).1
  have cv : value c r= -G r*w/D r := hv
  have cd : HeightTwoReferenceSeries.deriv c r=w*(A r+(N:ℝ)*G r/(r*D r)) := hd
  have term0 : 0≤(N:ℝ)*G r/(r*D r) := by positivity
  have cp0 : 0<HeightTwoReferenceSeries.deriv c r := by
    rw [cd]
    exact mul_pos w0 (by linarith [hb.2.2.2.2.2.1])
  have cu k (hk : 3≤N+k) : c k≤1 := by
    have har : (a (N+k):ℝ)≤2 := by exact_mod_cast (abs_le.mp (ha (N+k))).2
    have her : (1:ℝ)≤referenceInt (N+k) := by exact_mod_cast ref_ge_one hk
    dsimp [c]
    push_cast
    linarith
  have cw : w<1 := by
    by_cases hn : N≤2
    · exact (early_multiplier hl hr hg hN hn).1.trans (by norm_num)
    · have cpu : HeightTwoReferenceSeries.deriv c r≤1/(1-r)^2 := by
        rw [deriv_eq_affine r0.le r1 cb]
        simpa using affine_weight_upper r0.le r1 (fun k=>cb (1+k)) (B:=1)
          (fun k=>cu (1+k) (by omega))
      have cp5 : HeightTwoReferenceSeries.deriv c r<5 := cpu.trans_lt (derivative_majorant hl hr hg)
      have a5 := hb.2.2.2.2.2.1
      nlinarith [cd]
  have cvsmall : -1/3000<value c r ∧ value c r<0 := by
    rw [cv]
    exact tail_value_bounds hl hr hg w0 cw
  have cpearly (hn : N≤2) : HeightTwoReferenceSeries.deriv c r<1/50 := by
    have he := early_multiplier hl hr hg hN hn
    have ah := hb.2.2.2.2.2.2
    have hsum : A r+(N:ℝ)*G r/(r*D r)<15/2+1/500 := by linarith
    have hh : w*(A r+(N:ℝ)*G r/(r*D r))<(1/400)*(15/2+1/500) := by
      have hsum0 : 0<A r+(N:ℝ)*G r/(r*D r) := by linarith [hb.2.2.2.2.2.1]
      exact (mul_lt_mul_of_pos_right he.1 hsum0).trans (mul_lt_mul_of_pos_left hsum (by norm_num))
    rw [cd]
    linarith
  have ci0 : c 0≠0 := by
    dsimp [c]
    simp only [add_zero,Int.cast_eq_zero,sub_eq_zero]
    exact hne
  have weight : weighted c r=r*HeightTwoReferenceSeries.deriv c r := weighted_eq_mul_deriv r0.le r1 cb
  have cperiod k (hk : 4≤N+k) : c k≤beta (N+k) := by
    have he := reference_periodic_deficit hk
    have har : (a (N+k):ℝ)≤2 := by exact_mod_cast (abs_le.mp (ha (N+k))).2
    dsimp [c]
    rw [Int.cast_sub,referenceInt_cast]
    linarith
  have betab m k : |beta (m+k)|≤1 := by unfold beta; split_ifs <;> norm_num
  rcases lt_or_gt_of_ne ci0 with hneg | hpos
  · have cn : c 0≤ -1 := by
      have hi : a N-referenceInt N<0 := by exact_mod_cast (show ((a N-referenceInt N:ℤ):ℝ)<0 by simpa [c] using hneg)
      have hi' : a N-referenceInt N≤ -1 := by omega
      simpa [c] using (show ((a N-referenceInt N:ℤ):ℝ)≤ -1 by exact_mod_cast hi')
    by_cases hn3 : 3≤N
    · have ht := value_mono r0.le r1 (fun k=>cb (1+k)) (betab (N+1))
        (fun k=>by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cperiod (1+k) (by omega))
      have hp := shift_value r0.le r1 cb 1
      norm_num at hp
      have hbval := beta_value_bound r0.le r1 (N+1)
      have estimate : value c r≤ -1+r*((1+r)/D r) := by nlinarith [ht,hp]
      have ident : -1+r*((1+r)/D r)= -G r/D r := by
        have dn : 1-r^3≠0 := ne_of_gt d0
        dsimp [G,D]
        field_simp [dn]
        ring
      rw [ident,cv] at estimate
      have hh := (div_le_div_iff_of_pos_right d0).1 estimate
      nlinarith
    · have hn2 : N=1 ∨ N=2 := by omega
      rcases hn2 with hn1 | hn2
      · have amin : (-2:ℝ)≤a 1 := by exact_mod_cast (abs_le.mp (ha 1)).1
        simp [c,hn1,referenceInt] at hneg
        linarith
      · have c0 : c 0= -1 := by
          have amin : (-2:ℝ)≤a 2 := by exact_mod_cast (abs_le.mp (ha 2)).1
          have cc : c 0=(a 2:ℝ)+1 := by simp [c,hn2,referenceInt]
          linarith
        have hs := linear_tail r0.le r1 cb 5
        norm_num [Finset.sum_range_succ,c0] at hs
        have tail := affine_weight_lower r0.le r1 (fun k=>cb (5+k)) (B:= -4) (fun k=>clo (5+k))
        have h1 := cu 1 (by omega)
        have h2 := cu 2 (by omega)
        have h3 := cu 3 (by omega)
        have hh : r*HeightTwoReferenceSeries.deriv c r-4*value c r≥
            4-3*r-2*r^2-r^3-4*r^5/(1-r)^2 := by
          rw [weight] at hs
          have ht := mul_le_mul_of_nonneg_left tail (pow_nonneg r0.le 5)
          have t1 := mul_le_mul_of_nonneg_right h1 r0.le
          have t2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg r)
          have t3 := mul_le_mul_of_nonneg_right h3 (pow_nonneg r0.le 3)
          have he : r^5*((-4)/(1-r)^2)= -4*r^5/(1-r)^2 := by ring
          rw [he] at ht
          simp only [div_eq_mul_inv] at ht ⊢
          nlinarith only [hs,ht,t1,t2,t3]
        have hbneg := negative_deviation_bound hl hr cvsmall.1
        have hrne := ne_of_gt r0
        have he : (4*value c r/r+4/r-3-2*r-r^2-4*r^4/(1-r)^2)*r=
            4*value c r+4-3*r-2*r^2-r^3-4*r^5/(1-r)^2 := by
          field_simp
          ring
        have hmult := mul_lt_mul_of_pos_right hbneg r0
        have hsmall := cpearly (by omega)
        nlinarith only [hh,he,hmult,hsmall,r0]
  · have cone : 1≤c 0 := by
      have hi : 0<a N-referenceInt N := by exact_mod_cast (show 0<((a N-referenceInt N:ℤ):ℝ) by simpa [c] using hpos)
      have hi' : 1≤a N-referenceInt N := by omega
      simpa [c] using (show (1:ℝ)≤((a N-referenceInt N:ℤ):ℝ) by exact_mod_cast hi')
    have coeff : -2*c 0-c 1*r≤ -2+2*r := by
      by_cases hc0 : 2≤c 0
      · nlinarith [clo 1]
      · by_cases hc1 : -2≤c 1
        · nlinarith
        · have c0eq : c 0=1 := by
            have hh0 : a N-referenceInt N<2 := by exact_mod_cast (show ((a N-referenceInt N:ℤ):ℝ)<2 by simpa [c] using lt_of_not_ge hc0)
            have hh1 : 1≤a N-referenceInt N := by exact_mod_cast (show (1:ℝ)≤((a N-referenceInt N:ℤ):ℝ) by simpa [c] using cone)
            have hi : a N-referenceInt N=1 := by omega
            change ((a (N+0)-referenceInt (N+0):ℤ):ℝ)=1
            simpa only [Nat.add_zero] using (show ((a N-referenceInt N:ℤ):ℝ)=1 by exact_mod_cast hi)
          have c1lo : c 1≤ -3 := by
            have hh : a (N+1)-referenceInt (N+1)< -2 := by exact_mod_cast (show ((a (N+1)-referenceInt (N+1):ℤ):ℝ)< -2 by exact lt_of_not_ge hc1)
            change ((a (N+1)-referenceInt (N+1):ℤ):ℝ)≤ -3
            exact_mod_cast (show a (N+1)-referenceInt (N+1)≤ -3 by omega)
          have hn2 : 2≤N := by
            by_contra hn
            have hnlt : N<2 := lt_of_not_ge hn
            have hn1 : N=1 := by omega
            have amin : (-2:ℝ)≤a 2 := by exact_mod_cast (abs_le.mp (ha 2)).1
            have cc : c 1=(a 2:ℝ)+1 := by simp [c,hn1,referenceInt]
            linarith
          have ht := value_mono r0.le r1 (fun k=>cb (2+k)) (betab (N+2))
            (fun k=>by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using cperiod (2+k) (by omega))
          have hp := shift_value r0.le r1 cb 2
          norm_num [Finset.sum_range_succ] at hp
          have bt := second_tail_bound hl hr hg (N+2)
          have ht' := mul_le_mul_of_nonneg_left ht (sq_nonneg r)
          have cc := mul_le_mul_of_nonneg_right c1lo r0.le
          nlinarith [cvsmall.1,hb.1,c0eq]
    have hs := linear_tail r0.le r1 cb 3
    norm_num [Finset.sum_range_succ] at hs
    have tail := affine_weight_upper r0.le r1 (fun k=>cb (3+k)) (B:=1) (fun k=>cu (3+k) (by omega))
    have ht := mul_le_mul_of_nonneg_left tail (pow_nonneg r0.le 3)
    rw [weight] at hs
    have rhs : r*HeightTwoReferenceSeries.deriv c r≤ -2*c 0-c 1*r+r^3/(1-r)^2+2*value c r := by
      simp only [div_eq_mul_inv] at ht ⊢
      nlinarith only [hs,ht]
    have bound := positive_deviation_bound hl hr
    have he : (r^2/(1-r)^2-2/r+2)*r=r^3/(1-r)^2-2+2*r := by field_simp; ring
    have hh := mul_lt_mul_of_pos_right bound r0
    nlinarith [cvsmall.2]

end ArithmeticTopology.HeightTwoDeviationContradiction
#print axioms ArithmeticTopology.HeightTwoDeviationContradiction.no_deviation
