import ArithmeticTopology.HeightTwoDeviationBounds

/-! Exact series identities for the Tribonacci reference expansion. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoReferenceSeries
open scoped BigOperators
open HeightTwoDeviationBounds

def value (b : ℕ→ℝ) (r : ℝ) := ∑' n : ℕ, b n*r^n
def weighted (b : ℕ→ℝ) (r : ℝ) := ∑' n : ℕ, (n:ℝ)*b n*r^n
def deriv (b : ℕ→ℝ) (r : ℝ) := ∑' n : ℕ, (n+1:ℝ)*b (n+1)*r^n

theorem bounded_summable {r M : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n, |b n|≤M) : Summable (fun n => b n*r^n) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  apply Summable.of_norm_bounded _ ((hasSum_geometric_of_norm_lt_one hn).mul_left M).summable
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr0 _)]
  exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hr0 n)

theorem weighted_summable {r M : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n, |b n|≤M) : Summable (fun n : ℕ => (n:ℝ)*b n*r^n) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  apply Summable.of_norm_bounded _ ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left M).summable
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg n),abs_of_nonneg (pow_nonneg hr0 _)]
  calc
    _ ≤ (n:ℝ)*M*r^n := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb n) (Nat.cast_nonneg n)) (pow_nonneg hr0 _)
    _ = _ := by ring

theorem shift_value {r M : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n, |b n|≤M) (N : ℕ) :
    r^N*value (fun k=>b (N+k)) r=value b r-∑k∈Finset.range N,b k*r^k := by
  have hs := (bounded_summable hr0 hr1 hb).sum_add_tsum_nat_add N
  have he : (∑'k : ℕ,b (k+N)*r^(k+N))=r^N*value (fun k=>b (N+k)) r := by
    rw [value,←tsum_mul_left]
    apply tsum_congr
    intro k
    rw [Nat.add_comm k N,pow_add]
    ring
  rw [he] at hs
  exact (eq_sub_iff_add_eq).2 (by simpa [value,add_comm] using hs)

theorem shift_weighted {r M : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n, |b n|≤M) (N : ℕ) :
    r^N*((N:ℝ)*value (fun k=>b (N+k)) r+weighted (fun k=>b (N+k)) r)=
      weighted b r-∑k∈Finset.range N,(k:ℝ)*b k*r^k := by
  have hs := (weighted_summable hr0 hr1 hb).sum_add_tsum_nat_add N
  have hbt k : |b (N+k)|≤M := hb _
  have hv := bounded_summable hr0 hr1 hbt
  have hw := weighted_summable hr0 hr1 hbt
  have he : (∑'k : ℕ,(k+N:ℝ)*b (k+N)*r^(k+N))=
      r^N*((N:ℝ)*value (fun k=>b (N+k)) r+weighted (fun k=>b (N+k)) r) := by
    rw [value,weighted,←tsum_mul_left,← (hv.mul_left (N:ℝ)).tsum_add hw,←tsum_mul_left]
    apply tsum_congr
    intro k
    rw [Nat.add_comm k N,pow_add]
    ring
  simp only [Nat.cast_add] at hs
  rw [he] at hs
  exact (eq_sub_iff_add_eq).2 (by simpa [weighted,add_comm] using hs)

theorem weighted_eq_mul_deriv {r M : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {b : ℕ→ℝ} (hb : ∀n, |b n|≤M) : weighted b r=r*deriv b r := by
  have hs := (weighted_summable hr0 hr1 hb).tsum_eq_zero_add
  simp only [Nat.cast_zero,zero_mul,zero_add] at hs
  rw [weighted,hs,deriv,←tsum_mul_left]
  apply tsum_congr
  intro k
  rw [pow_succ]
  push_cast
  ring

def reference (n : ℕ) : ℝ :=
  if n=0 then 1 else if n=1 then -2 else if n=2 then -1 else if n=3 then 1
  else if n%3=0 then 2 else 1

def correction (n : ℕ) : ℝ := if n=1 then 3 else if n=2 then 2 else if n=3 then 1 else 0

private theorem reference_bound (n : ℕ) : |reference n|≤2 := by
  unfold reference
  split_ifs <;> norm_num

private theorem correction_bound (n : ℕ) : |correction n|≤3 := by
  unfold correction
  split_ifs <;> norm_num

private theorem reference_shift (n : ℕ) : reference (n+3)=reference n+correction n := by
  by_cases hn : n≤3
  · interval_cases n <;> norm_num [reference,correction]
  · have hmod : (n+3)%3=n%3 := by omega
    simp [reference,correction,hmod,show n≠0 by omega,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega,
      show n+3≠0 by omega,show n+3≠1 by omega,show n+3≠2 by omega,show n+3≠3 by omega]

private theorem correction_values (r : ℝ) :
    value correction r=3*r+2*r^2+r^3 ∧ weighted correction r=3*r+4*r^2+3*r^3 := by
  have hz : ∀ n∉Finset.range 4, correction n=0 := by
    intro n hn
    have h4 : 4≤n := by simpa using hn
    simp [correction,show n≠1 by omega,show n≠2 by omega,show n≠3 by omega]
  constructor
  · rw [value,tsum_eq_sum (s:=Finset.range 4) (fun n hn=>by rw [hz n hn,zero_mul])]
    norm_num [Finset.sum_range_succ,correction]
  · rw [weighted,tsum_eq_sum (s:=Finset.range 4) (fun n hn=>by rw [hz n hn,mul_zero,zero_mul])]
    norm_num [Finset.sum_range_succ,correction]

/-- The exact rational reference series and its weighted value. -/
theorem reference_values {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    value reference r=(G r)^2/D r ∧ weighted reference r= -r*G r*A r := by
  have hv := bounded_summable hr0 hr1 reference_bound
  have hw := weighted_summable hr0 hr1 reference_bound
  have hcv := bounded_summable hr0 hr1 correction_bound
  have hcw := weighted_summable hr0 hr1 correction_bound
  have hs k : reference (3+k)=reference k+correction k := by simpa [Nat.add_comm] using reference_shift k
  have sv : value (fun k=>reference (3+k)) r=value reference r+value correction r := by
    rw [value,value,value,←hv.tsum_add hcv]
    apply tsum_congr
    intro k
    rw [hs]
    ring
  have sw : weighted (fun k=>reference (3+k)) r=weighted reference r+weighted correction r := by
    rw [weighted,weighted,weighted,←hw.tsum_add hcw]
    apply tsum_congr
    intro k
    rw [hs]
    ring
  have ev := shift_value hr0 hr1 reference_bound 3
  have ew := shift_weighted hr0 hr1 reference_bound 3
  rw [sv,(correction_values r).1] at ev
  rw [sv,sw,(correction_values r).1,(correction_values r).2] at ew
  norm_num [Finset.sum_range_succ,reference] at ev ew
  have r3 : r^3<1 := by nlinarith [pow_lt_one₀ hr0 hr1 (by norm_num : 3≠0)]
  have dn : D r≠0 := by dsimp [D]; linarith
  have fv : value reference r=(G r)^2/D r := by
    apply (eq_div_iff dn).2
    dsimp [D,G]
    nlinarith [ev]
  refine ⟨fv,?_⟩
  rw [fv] at ew
  have et : r^3*(3*((G r)^2/D r+(3*r+2*r^2+r^3))+
      (-r*G r*A r+(3*r+4*r^2+3*r^3)))=
      -r*G r*A r-(-(2*r)+-(2*r^2)) := by
    dsimp [A]
    field_simp [dn]
    dsimp [G,D]
    ring
  have ee : (weighted reference r-(-r*G r*A r))*(1-r^3)=0 := by
    linear_combination et-ew
  exact (mul_eq_zero.mp ee).resolve_right (by linarith) |> sub_eq_zero.mp

end ArithmeticTopology.HeightTwoReferenceSeries
#print axioms ArithmeticTopology.HeightTwoReferenceSeries.reference_values
