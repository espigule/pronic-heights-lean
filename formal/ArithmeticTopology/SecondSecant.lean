import ArithmeticTopology.RealAccumulation

/-! A second divided difference at z, conjugate z and a fixed real center.
Its polynomial definition removes every diagonal singularity. -/
noncomputable section
open Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace ArithmeticTopology.SecondSecant
open RealAccumulation MonicRootSeries

def power (t : ℂ) : ℕ→ℂ→ℂ
  | 0,_ => 1
  | n+1,z => powerSecant (n+1) z+t*power t n z

private theorem first_recurrence (n : ℕ) (z : ℂ) :
    powerSecant (n+1) z=z^(n+1)+conj z*powerSecant n z := by
  simpa [powerSecant] using geom_sum₂_succ_eq z (conj z) (n:=n+1)

/-- Exact elimination of the linear coefficient at three interpolation nodes. -/
theorem power_identity (n : ℕ) (z t : ℂ) :
    z^(n+2)-t^(n+2)-(z-t)*powerSecant (n+1) z=
      -(z-t)*(conj z-t)*power t n z := by
  induction n with
  | zero => norm_num [power,powerSecant,Finset.sum_range_succ]; ring
  | succ n ih =>
    rw [power,first_recurrence (n+1)]
    rw [show n+1+2=(n+2)+1 by omega,pow_succ,pow_succ]
    linear_combination t*ih

theorem power_continuous (t : ℂ) (n : ℕ) : Continuous (power t n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (powerSecant_continuous (n+1)).add (continuous_const.mul ih)

/-- A quadratic geometric majorant is uniform in all interpolation nodes. -/
theorem power_norm_le {t z : ℂ} {r : ℝ} (ht : ‖t‖≤r) (hz : ‖z‖≤r) (n : ℕ) :
    ‖power t n z‖≤(n+2:ℝ)^2*r^n := by
  have hr0 : 0≤r := (norm_nonneg t).trans ht
  induction n with
  | zero => norm_num [power]
  | succ n ih =>
    simp only [Nat.cast_add,Nat.cast_one]
    calc
      ‖power t (n+1) z‖ ≤ ‖powerSecant (n+1) z‖+‖t*power t n z‖ := norm_add_le _ _
      _ ≤ (n+2:ℝ)*r^(n+1)+r*((n+2:ℝ)^2*r^n) := by
        rw [norm_mul]
        exact add_le_add (by convert powerSecant_norm_le (n+1) hz using 1; push_cast; ring)
          (mul_le_mul ht ih (norm_nonneg _) hr0)
      _ ≤ (n+1+2:ℝ)^2*r^(n+1) := by
        rw [pow_succ]
        have hh : 0≤(n+2:ℝ)*r*r^n := by positivity
        nlinarith [hh]

/-- On the diagonal the divided difference is the binomial coefficient of order two. -/
theorem power_diagonal (t : ℝ) (n : ℕ) :
    power (t:ℂ) n (t:ℂ)=((n+2).choose 2:ℂ)*(t:ℂ)^n := by
  induction n with
  | zero => norm_num [power]
  | succ n ih =>
    rw [power,powerSecant_ofReal,ih,pow_succ]
    have hc : (n+1+2).choose 2=(n+2).choose 2+(n+2) := by
      rw [show n+1+2=(n+2)+1 by omega,Nat.choose_succ_succ]
      simp [Nat.choose_one_right,add_comm]
    rw [hc]
    push_cast
    ring

def series (d : ℕ→ℤ) (z t : ℂ) : ℂ := -∑' n : ℕ,(d (n+1):ℂ)*power t n z

private theorem majorant_summable {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (H : ℝ) :
    Summable (fun n : ℕ=>H*(n+2:ℝ)^2*r^n) := by
  have hn : ‖r‖<1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0 := summable_geometric_of_norm_lt_one hn
  convert ((h2.add (h1.mul_left 4)).add (h0.mul_left 4)).mul_left H using 1
  ext n
  simp only [pow_one]
  ring

private theorem term_bound {h : ℤ} (hh : 0≤h) {d : ℕ→ℤ} (hd : ∀n,|d n|≤h)
    {z t : ℂ} {r : ℝ} (ht : ‖t‖≤r) (hz : ‖z‖≤r) (n : ℕ) :
    ‖(d (n+1):ℂ)*power t n z‖≤(h:ℝ)*(n+2:ℝ)^2*r^n := by
  have hb : ‖(d (n+1):ℂ)‖≤(h:ℝ) := by rw [Complex.norm_intCast]; exact_mod_cast hd (n+1)
  rw [norm_mul,mul_assoc]
  exact mul_le_mul hb (power_norm_le ht hz n) (norm_nonneg _) (by exact_mod_cast hh)

theorem series_summable {h : ℤ} (hh : 0≤h) {d : ℕ→ℤ} (hd : ∀n,|d n|≤h)
    {z t : ℂ} {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (ht : ‖t‖≤r) (hz : ‖z‖≤r) :
    Summable (fun n : ℕ=>(d (n+1):ℂ)*power t n z) :=
  Summable.of_norm_bounded _ (majorant_summable hr0 hr1 (h:ℝ)) (term_bound hh hd ht hz)

/-- Joint continuity in all bounded integer digits and the varying parameter. -/
theorem series_joint_continuous {h : ℤ} (hh : 0≤h) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1)
    {t : ℂ} (ht : ‖t‖≤r) :
    Continuous (fun x : DigitSpace h×closedBall (0:ℂ) r=>series (fun n=>(x.1 n).val) x.2.val t) := by
  apply Continuous.neg
  refine continuous_tsum (u:=fun n : ℕ=>(h:ℝ)*(n+2:ℝ)^2*r^n) ?_
    (majorant_summable hr0 hr1 (h:ℝ)) ?_
  · intro n
    have hd : Continuous (fun x : DigitSpace h×closedBall (0:ℂ) r=>((x.1 (n+1)).val:ℂ)) :=
      (continuous_of_discreteTopology : Continuous (fun a : ℤ=>(a:ℂ))).comp
        (continuous_subtype_val.comp ((continuous_apply (n+1)).comp continuous_fst))
    exact hd.mul ((power_continuous t n).comp (continuous_subtype_val.comp continuous_snd))
  · intro n x
    exact term_bound hh (fun k=>digit_abs_le (x.1 k)) ht
      (by simpa only [mem_closedBall,dist_zero_right] using x.2.property) n

end ArithmeticTopology.SecondSecant
#print axioms ArithmeticTopology.SecondSecant.power_identity
#print axioms ArithmeticTopology.SecondSecant.power_continuous
#print axioms ArithmeticTopology.SecondSecant.power_norm_le
#print axioms ArithmeticTopology.SecondSecant.power_diagonal
#print axioms ArithmeticTopology.SecondSecant.series_summable
#print axioms ArithmeticTopology.SecondSecant.series_joint_continuous
