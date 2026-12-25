import ArithmeticTopology.PronicScaleBounds

noncomputable section
namespace ArithmeticTopology.PronicScaleComparison
open PronicScaleBounds

theorem depth_bounds {ρ : ℝ} (hρ : 2≤ρ) {k m : ℕ} (hk : 1≤k) (hm : k≤m) :
    1/(2*ρ^(m-1))≤1/(2*ρ^(k-1)) ∧
    (m:ℝ)/(2*ρ^(m-1))≤(k:ℝ)/(2*ρ^(k-1)) := by
  have hρ0 : 0<ρ := by linarith
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : k+j-1=(k-1)+j := by omega
  rw [he,pow_add]
  have hp : 1≤ρ^j := one_le_pow₀ (by linarith : 1≤ρ)
  have hlin := linear_le_pow hρ hkR j
  have hd : 0<2*ρ^(k-1) := by positivity
  have hdj : 0<2*(ρ^(k-1)*ρ^j) := by positivity
  constructor
  · apply (div_le_div_iff₀ hdj hd).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp) hd.le]
  · apply (div_le_div_iff₀ hdj hd).mpr
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlin) hd.le]

theorem affine_depth_bound {ρ A B : ℝ} (hρ : 2≤ρ) (hA : 0≤A) (hB : 0≤B)
    {k m : ℕ} (hk : 1≤k) (hm : k≤m) :
    (A+B*(m:ℝ))/(2*ρ^(m-1))≤(A+B*(k:ℝ))/(2*ρ^(k-1)) := by
  obtain ⟨hD,hM⟩ := depth_bounds hρ hk hm
  have hDA := mul_le_mul_of_nonneg_left hD hA
  have hMB := mul_le_mul_of_nonneg_left hM hB
  calc
    _ = A*(1/(2*ρ^(m-1)))+B*((m:ℝ)/(2*ρ^(m-1))) := by ring
    _ ≤ A*(1/(2*ρ^(k-1)))+B*((k:ℝ)/(2*ρ^(k-1))) := add_le_add hDA hMB
    _ = _ := by ring

end ArithmeticTopology.PronicScaleComparison
#print axioms ArithmeticTopology.PronicScaleComparison.depth_bounds
#print axioms ArithmeticTopology.PronicScaleComparison.affine_depth_bound
