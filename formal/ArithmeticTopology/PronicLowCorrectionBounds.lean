import ArithmeticTopology.PronicLowTailBounds

noncomputable section
namespace ArithmeticTopology.PronicLowCorrectionBounds
open PronicLowTailBounds

theorem tail_remainder_bounds {x u v N ε M H : ℝ} {k : ℕ}
    (hx : 3999/1000≤x) (hk : 3≤k) (hu0 : 0≤u) (hu : u≤1/(4*x^k))
    (hv0 : 0≤v) (hv : v≤N) (hε : |ε|≤1) (hM : |M|≤H) :
    |u*(1/(x-1)^2+(k:ℝ)/(x-1))+v*(ε/(x-1)^2+M/(x-1))|≤
      1/225+N*(1/(x-1)^2+H/(x-1)) ∧
    |u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))+v*(ε/(x-1)^2+M/(x-1))|≤
      1/225+N*(1/(x-1)^2+H/(x-1)) := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hkR : 3≤(k:ℝ) := by exact_mod_cast hk
  have hkm1 : 0≤(k:ℝ)-1 := by linarith
  have hH : 0≤H := le_trans (abs_nonneg _) hM
  have hsigned : |ε/(x-1)^2+M/(x-1)|≤1/(x-1)^2+H/(x-1) := by
    calc
      _ ≤ |ε/(x-1)^2|+|M/(x-1)| := abs_add _ _
      _ = |ε|/(x-1)^2+|M|/(x-1) := by rw [abs_div,abs_div,abs_of_pos (sq_pos_of_pos hr),abs_of_pos hr]
      _ ≤ _ := by gcongr
  have hpert : |v*(ε/(x-1)^2+M/(x-1))|≤N*(1/(x-1)^2+H/(x-1)) := by
    rw [abs_mul,abs_of_nonneg hv0]
    calc
      _ ≤ v*(1/(x-1)^2+H/(x-1)) := mul_le_mul_of_nonneg_left hsigned hv0
      _ ≤ _ := by gcongr
  have hbase : u*(1/(x-1)^2+(k:ℝ)/(x-1))≤1/225 := by
    calc
      _ ≤ (1/(4*x^k))*(1/(x-1)^2+(k:ℝ)/(x-1)) := by gcongr
      _ ≤ _ := zero_layer_bound hx hk
  have hbase' : u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))≤1/225 := by
    calc
      _ ≤ u*(1/(x-1)^2+(k:ℝ)/(x-1)) := by gcongr; linarith
      _ ≤ _ := hbase
  constructor
  · calc
      _ ≤ |u*(1/(x-1)^2+(k:ℝ)/(x-1))|+|v*(ε/(x-1)^2+M/(x-1))| := abs_add _ _
      _ = u*(1/(x-1)^2+(k:ℝ)/(x-1))+|v*(ε/(x-1)^2+M/(x-1))| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add hbase hpert
  · calc
      _ ≤ |u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))|+|v*(ε/(x-1)^2+M/(x-1))| := abs_add _ _
      _ = u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))+|v*(ε/(x-1)^2+M/(x-1))| := by rw [abs_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add hbase' hpert

theorem positive_remainder_bound {x u v N K M T : ℝ} {k : ℕ}
    (hx : 3999/1000≤x) (hk : 3≤k) (hu0 : 0≤u) (hu : u≤1/(4*x^k)+v)
    (hv0 : 0≤v) (hv : v≤N) (hK0 : 0≤K) (hK : K≤(k:ℝ))
    (hM : 1≤M) (hsum : K+M=T) :
    |u*(1/(x-1)^2+K/(x-1))+v*(-1/(x-1)^2+M/(x-1))|≤
      1/225+N*T/(x-1) := by
  have hx0 : 0<x := by linarith
  have hr : 0<x-1 := by linarith
  have hr2 : 2≤x-1 := by linarith
  have hT : 0≤T := by linarith
  have hA : 0≤1/(x-1)^2+K/(x-1) := by positivity
  have hB : 0≤ -1/(x-1)^2+M/(x-1) := by
    have he : -1/(x-1)^2+M/(x-1)=(M*(x-1)-1)/(x-1)^2 := by field_simp; ring
    rw [he]
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hr2)]
  rw [abs_of_nonneg (add_nonneg (mul_nonneg hu0 hA) (mul_nonneg hv0 hB))]
  calc
    _ ≤ (1/(4*x^k)+v)*(1/(x-1)^2+K/(x-1))+v*(-1/(x-1)^2+M/(x-1)) := by gcongr
    _ = (1/(4*x^k))*(1/(x-1)^2+K/(x-1))+v*T/(x-1) := by rw [←hsum]; ring
    _ ≤ (1/(4*x^k))*(1/(x-1)^2+(k:ℝ)/(x-1))+N*T/(x-1) := by gcongr
    _ ≤ _ := add_le_add_right (zero_layer_bound hx hk) _

end ArithmeticTopology.PronicLowCorrectionBounds
#print axioms ArithmeticTopology.PronicLowCorrectionBounds.tail_remainder_bounds
#print axioms ArithmeticTopology.PronicLowCorrectionBounds.positive_remainder_bound
