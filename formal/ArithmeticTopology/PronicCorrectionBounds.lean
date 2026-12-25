import ArithmeticTopology.PronicScaleBounds

/-! Absolute bounds for the two elementary pieces of an outer-word correction. -/
noncomputable section
namespace ArithmeticTopology.PronicCorrectionBounds
open PronicScaleBounds

/-- A linear numerator and a bounded signed perturbation give the two
explicit geometric correction bounds used by actual outer words. -/
theorem scaled_remainder_bounds {x u v C N ε M H : ℝ} {k : ℕ}
    (hx : 2≤x) (hk : 1≤k) (hu0 : 0≤u) (hu : u≤C/x^k)
    (hv0 : 0≤v) (hv : v≤N) (hC : 0≤C) (_hN : 0≤N)
    (hε : |ε|≤1) (hM : |M|≤H) :
    |u*(1/(x-1)^2+(k:ℝ)/(x-1))+v*(ε/(x-1)^2+M/(x-1))|≤
      C/x*(1/(x-1)^2+1/(x-1))+N*(1/(x-1)^2+H/(x-1)) ∧
    |u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))+v*(ε/(x-1)^2+M/(x-1))|≤
      C*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+N*(1/(x-1)^2+H/(x-1)) := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hp : 0<x^k := pow_pos hx0 k
  have hkR : 1≤(k:ℝ) := by exact_mod_cast hk
  have hkm1 : 0≤(k:ℝ)-1 := by linarith
  have hH : 0≤H := le_trans (abs_nonneg _) hM
  obtain ⟨hlinear,hprev⟩ := scaled_linear_bounds hx hk
  have hconstant : 1/x^k≤1/x := by
    calc
      1/x^k≤(k:ℝ)/x^k := (div_le_div_iff_of_pos_right hp).mpr hkR
      _ ≤ 1/x := hlinear
  have hsigned : |ε/(x-1)^2+M/(x-1)|≤1/(x-1)^2+H/(x-1) := by
    calc
      _ ≤ |ε/(x-1)^2|+|M/(x-1)| := abs_add _ _
      _ = |ε|/(x-1)^2+|M|/(x-1) := by
        rw [abs_div,abs_div,abs_of_pos (sq_pos_of_pos hr),abs_of_pos hr]
      _ ≤ 1/(x-1)^2+H/(x-1) := by gcongr
  have hpert : |v*(ε/(x-1)^2+M/(x-1))|≤N*(1/(x-1)^2+H/(x-1)) := by
    rw [abs_mul,abs_of_nonneg hv0]
    calc
      _ ≤ v*(1/(x-1)^2+H/(x-1)) := mul_le_mul_of_nonneg_left hsigned hv0
      _ ≤ N*(1/(x-1)^2+H/(x-1)) := by gcongr
  have hbase : u*(1/(x-1)^2+(k:ℝ)/(x-1))≤C/x*(1/(x-1)^2+1/(x-1)) := by
    calc
      _ ≤ (C/x^k)*(1/(x-1)^2+(k:ℝ)/(x-1)) := by gcongr
      _ = C*((1/x^k)/(x-1)^2+((k:ℝ)/x^k)/(x-1)) := by ring
      _ ≤ C*((1/x)/(x-1)^2+(1/x)/(x-1)) := by gcongr
      _ = C/x*(1/(x-1)^2+1/(x-1)) := by ring
  have hbase' : u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))≤
      C*(1/(x*(x-1)^2)+1/(x^2*(x-1))) := by
    calc
      _ ≤ (C/x^k)*(1/(x-1)^2+((k:ℝ)-1)/(x-1)) := by gcongr
      _ = C*((1/x^k)/(x-1)^2+(((k:ℝ)-1)/x^k)/(x-1)) := by ring
      _ ≤ C*((1/x)/(x-1)^2+(1/x^2)/(x-1)) := by gcongr
      _ = C*(1/(x*(x-1)^2)+1/(x^2*(x-1))) := by field_simp
  constructor
  · calc
      _ ≤ |u*(1/(x-1)^2+(k:ℝ)/(x-1))|+|v*(ε/(x-1)^2+M/(x-1))| := abs_add _ _
      _ = u*(1/(x-1)^2+(k:ℝ)/(x-1))+|v*(ε/(x-1)^2+M/(x-1))| := by
        rw [abs_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add hbase hpert
  · calc
      _ ≤ |u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))|+|v*(ε/(x-1)^2+M/(x-1))| := abs_add _ _
      _ = u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))+|v*(ε/(x-1)^2+M/(x-1))| := by
        rw [abs_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add hbase' hpert

end ArithmeticTopology.PronicCorrectionBounds
#print axioms ArithmeticTopology.PronicCorrectionBounds.scaled_remainder_bounds
