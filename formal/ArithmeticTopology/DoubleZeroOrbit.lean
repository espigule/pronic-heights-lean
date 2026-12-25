import ArithmeticTopology.UniversalDoubleZeroBound
import ArithmeticTopology.CentralWords

/-! The actual digit tails of a normalized double zero form a bounded orbit
of the original real two-coordinate recurrence. -/
noncomputable section
namespace ArithmeticTopology.DoubleZeroOrbit

private theorem geometric_majorants {x : ℝ} (hx : 1<x) (H : ℝ) :
    HasSum (fun k : ℕ => H*(x⁻¹)^(k+1)) (H/(x-1)) ∧
    HasSum (fun k : ℕ => H*(k:ℝ)*(x⁻¹)^(k+1)) (H/(x-1)^2) := by
  have hx0 : 0<x := by linarith
  have hr0 : 0≤x⁻¹ := inv_nonneg.mpr hx0.le
  have hr1 : x⁻¹<1 := inv_lt_one_of_one_lt₀ hx
  have hrn : ‖x⁻¹‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg hr0]; exact hr1
  have hn : x-1≠0 := by linarith
  have hi : 1-x⁻¹≠0 := by linarith
  constructor
  · convert (hasSum_geometric_of_norm_lt_one hrn).mul_left (H*x⁻¹) using 1
    · ext k; rw [pow_succ]; ring
    · field_simp
  · convert (hasSum_coe_mul_geometric_of_norm_lt_one hrn).mul_right (H*x⁻¹) using 1
    · ext k; rw [pow_succ]; ring
    · field_simp; ring

/-- Every genuine value-one, weighted-value-zero bounded integer expansion
produces the exact marked orbit, with both geometric tail bounds. -/
theorem exists_bounded_orbit {h : ℕ} {x : ℝ} (hx : 1<x) {d : ℕ→ℤ}
    (hd : ∀ n, |d n|≤(h:ℤ))
    (hv : HasSum (fun n : ℕ => (d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n : ℕ => (n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0) :
    ∃ states : ℕ→ℝ×ℝ, states 0=(1,1) ∧
      (∀ n, |(states n).1|≤(h:ℝ)/(x-1) ∧ |(states n).2|≤(h:ℝ)/(x-1)^2) ∧
      ∀ n, states (n+1)=CentralWords.step x (states n) (d n) := by
  have hx0 : 0<x := by linarith
  have hxn : x≠0 := ne_of_gt hx0
  have hr0 : 0≤x⁻¹ := inv_nonneg.mpr hx0.le
  have hdR n : |(d n:ℝ)|≤(h:ℝ) := by exact_mod_cast hd n
  let p : ℕ→ℕ→ℝ := fun n k => (d (n+k):ℝ)*(x⁻¹)^(k+1)
  let v : ℕ→ℕ→ℝ := fun n k => -(k:ℝ)*(d (n+k):ℝ)*(x⁻¹)^(k+1)
  have hgeom := geometric_majorants hx (h:ℝ)
  have hpbound n k : ‖p n k‖≤(h:ℝ)*(x⁻¹)^(k+1) := by
    rw [Real.norm_eq_abs]
    dsimp [p]
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr0 _)]
    exact mul_le_mul_of_nonneg_right (hdR _) (pow_nonneg hr0 _)
  have hvbound n k : ‖v n k‖≤(h:ℝ)*(k:ℝ)*(x⁻¹)^(k+1) := by
    rw [Real.norm_eq_abs]
    dsimp [v]
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg k),abs_of_nonneg (pow_nonneg hr0 _)]
    calc
      _ ≤ (k:ℝ)*(h:ℝ)*(x⁻¹)^(k+1) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdR _) (Nat.cast_nonneg k)) (pow_nonneg hr0 _)
      _ = _ := by ring
  have hp n : Summable (p n) := Summable.of_norm_bounded _ hgeom.1.summable (hpbound n)
  have hvs n : Summable (v n) := Summable.of_norm_bounded _ hgeom.2.summable (hvbound n)
  let P : ℕ→ℝ := fun n => ∑' k, p n k
  let V : ℕ→ℝ := fun n => ∑' k, v n k
  have hpnext n : P n=(d n:ℝ)*x⁻¹+x⁻¹*P (n+1) := by
    have he := (hp n).tsum_eq_zero_add
    change P n=p n 0+∑' k, p n (k+1) at he
    rw [he]
    congr 1
    · simp [p]
    · dsimp [P]
      rw [← tsum_mul_left]
      apply tsum_congr
      intro k
      dsimp [p]
      rw [show n+(k+1)=(n+1)+k by omega,show k+1+1=(k+1)+1 by omega,pow_succ]
      ring
  have hvnext n : V n=x⁻¹*(V (n+1)-P (n+1)) := by
    have he := (hvs n).tsum_eq_zero_add
    change V n=v n 0+∑' k, v n (k+1) at he
    simp only [v,Nat.cast_zero,neg_zero,zero_mul,zero_add] at he
    rw [he]
    dsimp [V,P]
    rw [← (hvs (n+1)).tsum_sub (hp (n+1)),← tsum_mul_left]
    apply tsum_congr
    intro k
    dsimp [v,p]
    rw [show n+(k+1)=(n+1)+k by omega,pow_succ]
    push_cast
    ring
  have hP0 : P 0=1 := by simpa [P,p] using hv.tsum_eq
  have hV0 : V 0=1 := by
    have hdiff : HasSum (fun n : ℕ => -(n:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 1 := by
      convert hv.sub hw using 1
      · ext n; ring
      · norm_num
    simpa [V,v] using hdiff.tsum_eq
  refine ⟨fun n => (P n,V n),Prod.ext hP0 hV0,?_,?_⟩
  · intro n
    constructor
    · exact (tsum_of_norm_bounded hgeom.1 (hpbound n))
    · exact (tsum_of_norm_bounded hgeom.2 (hvbound n))
  · intro n
    have hp' : P (n+1)=x*P n-d n := by
      have he := hpnext n
      field_simp at he
      nlinarith
    have hv' : V (n+1)=x*V n+P (n+1) := by
      have he := hvnext n
      field_simp at he
      nlinarith
    apply Prod.ext
    · exact hp'
    · change V (n+1)=x*V n+x*P n-d n
      rw [hv',hp']
      ring

end ArithmeticTopology.DoubleZeroOrbit
#print axioms ArithmeticTopology.DoubleZeroOrbit.exists_bounded_orbit
