import ArithmeticTopology.HeightTwoDeviationContradiction

/-! The actual height-two double-zero exclusion below the Tribonacci reciprocal. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoFirstDeviation
open HeightTwoDeviationBounds HeightTwoReferenceSeries HeightTwoDeviationContradiction
open scoped BigOperators

/-- Actual bounded integer value-one and weighted-value-zero expansions cannot
occur in this rational interval below the Tribonacci reciprocal. -/
theorem no_double_zero {r : ℝ} (hl : 1359/2500≤r) (hr : r<6/11)
    (hg : 0<1-r-r^2-r^3) {d : ℕ→ℤ} (hd : ∀n,|d n|≤2)
    (hv : HasSum (fun n : ℕ=>(d n:ℝ)*r^(n+1)) 1)
    (hw : HasSum (fun n : ℕ=>(n+1:ℝ)*(d n:ℝ)*r^(n+1)) 0) : False := by
  have hb := interval_bounds hl hr (show 0<G r from hg)
  have r0 : 0<r := by linarith [hb.1]
  have r1 : r<1 := hb.2.1
  have d0 : 0<D r := by linarith [hb.2.2.2.1]
  let a : ℕ→ℤ := fun n=>match n with | 0=>1 | k+1=> -d k
  have hab n : |a n|≤2 := by cases n with
    | zero => norm_num [a]
    | succ k => simpa [a] using hd k
  have har n : |(a n:ℝ)|≤2 := by exact_mod_cast hab n
  have her n : |referenceInt n|≤2 := by unfold referenceInt; split_ifs <;> norm_num
  have href n : |reference n|≤2 := by rw [←referenceInt_cast]; exact_mod_cast her n
  have va : value (fun n=>(a n:ℝ)) r=0 := by
    have hs := (bounded_summable r0.le r1 har).tsum_eq_zero_add
    have he : (∑' n : ℕ,(a (n+1):ℝ)*r^(n+1))= -1 := by
      convert hv.neg.tsum_eq using 1
      apply tsum_congr
      intro n
      simp [a]
    rw [he] at hs
    simpa [value,a] using hs
  have wa : weighted (fun n=>(a n:ℝ)) r=0 := by
    have hs := (weighted_summable r0.le r1 har).tsum_eq_zero_add
    have he : (∑' n : ℕ,(n+1:ℝ)*(a (n+1):ℝ)*r^(n+1))=0 := by
      convert hw.neg.tsum_eq using 1
      · apply tsum_congr
        intro n
        simp [a]
      · norm_num
    simpa [weighted,he] using hs
  have hdiff : ∃n,a n≠referenceInt n := by
    by_contra! hn
    have eqf : (fun n=>(a n:ℝ))=reference := by funext n; rw [hn n,referenceInt_cast]
    rw [eqf,(reference_values r0.le r1).1] at va
    have : 0<(G r)^2/D r := div_pos (sq_pos_of_pos hg) d0
    linarith
  let N := Nat.find hdiff
  have hne : a N≠referenceInt N := Nat.find_spec hdiff
  have hmin k (hk : k<N) : a k=referenceInt k := by
    exact not_not.mp (Nat.find_min hdiff hk)
  have hN : 1≤N := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro n0
    simp [n0,a,referenceInt] at hne
  let b : ℕ→ℝ := fun n=>((a n-referenceInt n:ℤ):ℝ)
  have hbb n : |b n|≤4 := by
    dsimp [b]
    rw [←Int.cast_abs]
    exact_mod_cast (le_trans (abs_sub (a n) (referenceInt n)) (by linarith [hab n,her n]))
  have vb : value b r= -(G r)^2/D r := by
    have hs := (bounded_summable r0.le r1 har).tsum_sub (bounded_summable r0.le r1 href)
    have he : (∑'n : ℕ,((a n:ℝ)*r^n-reference n*r^n))=value b r := by
      apply tsum_congr
      intro n
      dsimp [b]
      rw [Int.cast_sub,referenceInt_cast]
      ring
    rw [he] at hs
    change value b r=value (fun n=>(a n:ℝ)) r-value reference r at hs
    rw [va,(reference_values r0.le r1).1] at hs
    simpa [neg_div] using hs
  have wb : weighted b r=r*G r*A r := by
    have hs := (weighted_summable r0.le r1 har).tsum_sub (weighted_summable r0.le r1 href)
    have he : (∑'n : ℕ,((n:ℝ)*(a n:ℝ)*r^n-(n:ℝ)*reference n*r^n))=weighted b r := by
      apply tsum_congr
      intro n
      dsimp [b]
      rw [Int.cast_sub,referenceInt_cast]
      ring
    rw [he] at hs
    change weighted b r=weighted (fun n=>(a n:ℝ)) r-weighted reference r at hs
    rw [wa,(reference_values r0.le r1).2] at hs
    linarith
  have prefixv : (∑k∈Finset.range N,b k*r^k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [b,hmin k (Finset.mem_range.mp hk)]
  have prefixw : (∑k∈Finset.range N,(k:ℝ)*b k*r^k)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [b,hmin k (Finset.mem_range.mp hk)]
  let c : ℕ→ℝ := fun k=>b (N+k)
  have hcb k : |c k|≤4 := hbb _
  have vc := shift_value r0.le r1 hbb N
  have wc := shift_weighted r0.le r1 hbb N
  rw [prefixv,vb,sub_zero] at vc
  rw [prefixw,wb,sub_zero] at wc
  change r^N*value c r= -(G r)^2/D r at vc
  change r^N*((N:ℝ)*value c r+weighted c r)=r*G r*A r at wc
  have rn : r≠0 := ne_of_gt r0
  have pn : r^N≠0 := pow_ne_zero N rn
  have dn : D r≠0 := ne_of_gt d0
  have cv : value c r= -G r*(G r/r^N)/D r := by
    apply (mul_left_cancel₀ pn)
    rw [vc]
    field_simp
    ring
  have cd : HeightTwoReferenceSeries.deriv c r=(G r/r^N)*(A r+(N:ℝ)*G r/(r*D r)) := by
    rw [weighted_eq_mul_deriv r0.le r1 hcb,cv] at wc
    apply (mul_left_cancel₀ (mul_ne_zero pn rn))
    field_simp [pn,rn,dn] at wc ⊢
    nlinarith [wc]
  exact no_deviation hl hr hg hab hN hne cv cd

end ArithmeticTopology.HeightTwoFirstDeviation
#print axioms ArithmeticTopology.HeightTwoFirstDeviation.no_double_zero
