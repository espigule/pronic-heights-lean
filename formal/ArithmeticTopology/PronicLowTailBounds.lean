import ArithmeticTopology.PronicLowFixedScale
import ArithmeticTopology.PronicScaleComparison

/-! Deep terminal scales make every remaining small-q layer uniformly small. -/
noncomputable section
namespace ArithmeticTopology.PronicLowTailBounds
open PronicLowFixedScale PronicScaleComparison

theorem deep_displacement {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m)
    (hs : 0≤PronicOuterWords.leftPhase q x m) :
    (q:ℝ)-x≤1/500000 ∧ (m:ℝ)*((q:ℝ)-x)≤11/500000 ∧ (q:ℝ)-1/1000≤x := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hρ : 2≤(q:ℝ)-1/2 := by linarith
  have hd := phase_displacement hq hx hxq hs
  obtain ⟨hD,hM⟩ := depth_bounds hρ (by norm_num : 1≤11) hm
  have hb : 1/(2*((q:ℝ)-1/2)^10)≤1/500000 := by
    calc
      _ ≤ 1/(2*(7/2:ℝ)^10) := by gcongr; linarith
      _ ≤ _ := by norm_num
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hD hM
  have hd' := le_trans hd (le_trans hD hb)
  have hm' : (m:ℝ)*((q:ℝ)-x)≤11/500000 := by
    calc
      _ ≤ (m:ℝ)*(1/(2*((q:ℝ)-1/2)^(m-1))) := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)
      _ = (m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) := by ring
      _ ≤ 11/(2*((q:ℝ)-1/2)^10) := hM
      _ = 11*(1/(2*((q:ℝ)-1/2)^10)) := by ring
      _ ≤ 11*(1/500000) := by gcongr
      _ = _ := by norm_num
  exact ⟨hd',hm',by linarith⟩

theorem tail_linear {x : ℝ} (hx : 2≤x) {k : ℕ} (hk : 3≤k) :
    1/x^k≤1/x^3 ∧ (k:ℝ)/x^k≤3/x^3 := by
  have hx0 : 0<x := by linarith
  have hpow : x^k=x^(k-1)*x := by rw [←pow_succ]; congr 1; omega
  have hp : x^3≤x^k := pow_le_pow_right₀ (by linarith : 1≤x) hk
  have hm := (depth_bounds hx (by norm_num : 1≤3) hk).2
  norm_num only [Nat.reduceSub,Nat.cast_ofNat] at hm
  refine ⟨one_div_le_one_div_of_le (by positivity) hp,?_⟩
  calc
    (k:ℝ)/x^k=((k:ℝ)/(2*x^(k-1)))*(2/x) := by rw [hpow]; field_simp; ring
    _ ≤ (3/(2*x^2))*(2/x) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = 3/x^3 := by field_simp; ring

/-- The zero-phase contribution of every offset at least three is smaller
than1/225; this retains the actual layer correction in the estimate. -/
theorem zero_layer_bound {x : ℝ} (hx : 3999/1000≤x) {k : ℕ} (hk : 3≤k) :
    1/(4*x^k)*(1/(x-1)^2+(k:ℝ)/(x-1))≤1/225 := by
  have hx2 : 2≤x := by linarith
  have hr : 0<x-1 := by linarith
  obtain ⟨h0,h1⟩ := tail_linear hx2 hk
  calc
    _ = (1/4)*((1/x^k)/(x-1)^2+((k:ℝ)/x^k)/(x-1)) := by ring
    _ ≤ (1/4)*((1/x^3)/(x-1)^2+(3/x^3)/(x-1)) := by gcongr
    _ = 1/(4*x^3)*(1/(x-1)^2+3/(x-1)) := by ring
    _ ≤ 1/(4*(3999/1000:ℝ)^3)*(1/(2999/1000:ℝ)^2+3/(2999/1000:ℝ)) := by
      gcongr <;> linarith
    _ ≤ _ := by norm_num

end ArithmeticTopology.PronicLowTailBounds
#print axioms ArithmeticTopology.PronicLowTailBounds.deep_displacement
#print axioms ArithmeticTopology.PronicLowTailBounds.tail_linear
#print axioms ArithmeticTopology.PronicLowTailBounds.zero_layer_bound
