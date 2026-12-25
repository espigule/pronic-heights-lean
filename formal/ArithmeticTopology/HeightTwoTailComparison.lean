import ArithmeticTopology.HeightTwoReferenceSeries

noncomputable section
namespace ArithmeticTopology.HeightTwoTailComparison
open HeightTwoReferenceSeries
open scoped BigOperators

private theorem unit_weights {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    HasSum (fun n : ℕ => (n+1:ℝ)*r^n) (1/(1-r)^2) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  convert (hasSum_coe_mul_geometric_of_norm_lt_one hn).add (hasSum_geometric_of_norm_lt_one hn) using 1
  · ext n
    ring
  · have hn0 : 1-r≠0 := by linarith
    field_simp
    ring

/-- A coefficient upper bound controls the weighted tail with its value included. -/
theorem affine_weight_upper {r M B : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n,|b n|≤M) (hB : ∀n,b n≤B) :
    weighted b r+value b r≤B/(1-r)^2 := by
  have hv := bounded_summable hr0 hr1 hb
  have hw := weighted_summable hr0 hr1 hb
  have he : weighted b r+value b r=∑'n : ℕ,(n+1:ℝ)*b n*r^n := by
    rw [weighted,value,←hw.tsum_add hv]
    apply tsum_congr
    intro n
    ring
  rw [he]
  have hm := (unit_weights hr0 hr1).mul_left B
  have hs : Summable (fun n : ℕ=>(n+1:ℝ)*b n*r^n) := by
    convert hw.add hv using 1
    ext n
    ring
  calc
    _ ≤ ∑'n : ℕ,B*((n+1:ℝ)*r^n) := hs.tsum_le_tsum (fun n=>by
      have hh := mul_le_mul_of_nonneg_left (hB n) (show 0≤(n+1:ℝ)*r^n by positivity)
      nlinarith [hh]) hm.summable
    _ = B/(1-r)^2 := by rw [hm.tsum_eq]; ring

/-- The corresponding lower estimate permits negative coefficient bounds. -/
theorem affine_weight_lower {r M B : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n,|b n|≤M) (hB : ∀n,B≤b n) :
    B/(1-r)^2≤weighted b r+value b r := by
  have hneg n : |(-b n)|≤M := by simpa using hb n
  have hh := affine_weight_upper hr0 hr1 hneg (B:= -B) (fun n=>neg_le_neg (hB n))
  have hv : value (fun n=> -b n) r= -value b r := by
    rw [value,value,←tsum_neg]
    apply tsum_congr
    intro n
    ring
  have hw : weighted (fun n=> -b n) r= -weighted b r := by
    rw [weighted,weighted,←tsum_neg]
    apply tsum_congr
    intro n
    ring
  rw [hv,hw,neg_div] at hh
  linarith

/-- A shifted derivative is the affine-weighted sum of the shifted coefficients. -/
theorem deriv_eq_affine {r M : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n,|b n|≤M) :
    deriv b r=weighted (fun k=>b (1+k)) r+value (fun k=>b (1+k)) r := by
  have ht k : |b (1+k)|≤M := hb _
  rw [HeightTwoReferenceSeries.deriv,weighted,value,←(weighted_summable hr0 hr1 ht).tsum_add (bounded_summable hr0 hr1 ht)]
  apply tsum_congr
  intro k
  rw [Nat.add_comm 1 k]
  ring

/-- Removing a finite prefix from weighted minus linear-value combinations leaves
only positive weights in the tail. -/
theorem linear_tail {r M : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n,|b n|≤M) (N : ℕ) :
    weighted b r-((N:ℝ)-1)*value b r=
      (∑k∈Finset.range N,((k:ℝ)-((N:ℝ)-1))*b k*r^k)+
      r^N*(weighted (fun k=>b (N+k)) r+value (fun k=>b (N+k)) r) := by
  have hv := shift_value hr0 hr1 hb N
  have hw := shift_weighted hr0 hr1 hb N
  have he : (∑k∈Finset.range N,((k:ℝ)-((N:ℝ)-1))*b k*r^k)=
      (∑k∈Finset.range N,(k:ℝ)*b k*r^k)-((N:ℝ)-1)*(∑k∈Finset.range N,b k*r^k) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [he]
  nlinarith [hv,hw]

end ArithmeticTopology.HeightTwoTailComparison
#print axioms ArithmeticTopology.HeightTwoTailComparison.affine_weight_upper
#print axioms ArithmeticTopology.HeightTwoTailComparison.affine_weight_lower
#print axioms ArithmeticTopology.HeightTwoTailComparison.deriv_eq_affine
#print axioms ArithmeticTopology.HeightTwoTailComparison.linear_tail
