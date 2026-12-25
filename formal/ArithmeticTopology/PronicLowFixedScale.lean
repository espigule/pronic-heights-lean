import ArithmeticTopology.PronicLowFixedError
import ArithmeticTopology.PronicFixedCells
import ArithmeticTopology.PronicScaleBounds

/-! Scale bounds and exact affine-cell binding for genuine fixed words. -/
noncomputable section
namespace ArithmeticTopology.PronicLowFixedScale
open CentralWords PronicOuterWords PronicFixedCoordinates PronicLowFixedError
open PronicFixedCells PronicFixedLayerDrift

/-- The nonnegative left phase supplies the terminal displacement scale. -/
theorem phase_displacement {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hs : 0≤leftPhase q x m) :
    (q:ℝ)-x≤1/(2*((q:ℝ)-1/2)^(m-1)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  have hp := pow_le_pow_left₀ hρ.le hx (m-1)
  have hd : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hs' : 2*((q:ℝ)-x)*x^(m-1)≤1 := by unfold leftPhase PronicPhaseNormalization.phase at hs; linarith
  apply (le_div_iff₀ (by positivity : 0<2*((q:ℝ)-1/2)^(m-1))).mpr
  have hg := mul_le_mul_of_nonneg_left hp (show 0≤2*((q:ℝ)-x) by positivity)
  nlinarith

/-- Both trace errors for the actual W cell are bounded by 2m D_m,
at precisely the cell's central T coordinate. -/
theorem fixedW_cell_error {q : ℤ} {x eta : ℝ} {m i : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hi : i≤1)
    (hs : 0≤leftPhase q x m) (hz : x^(m+i)*leftPhase q x m≤5*(q:ℝ)/4) :
    |(run x (1,1) (fixedW q m i)).2-
      ((WCell q i eta).v-(WCell q i eta).slope*(-centralW q x m))|<
        2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) ∧
    |(run x (1,1) (fixedW q m i)).1+(run x (1,1) (fixedW q m i)).2-
      ((WCell q i eta).s-(WCell q i eta).slope*(-centralW q x m))|<
        2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) := by
  obtain ⟨hv,hs'⟩ := fixedW_error hq hx hxq hm hi hs hz
  have hd := phase_displacement hq hx hxq.le hs
  have hmd : 2*(m:ℝ)*((q:ℝ)-x)≤2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) := by
    calc
      _ ≤ 2*(m:ℝ)*(1/(2*((q:ℝ)-1/2)^(m-1))) := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤2*m)
      _ = _ := by ring
  constructor
  · convert lt_of_lt_of_le hv hmd using 1
    dsimp [WCell]
    congr 1
    ring
  · convert lt_of_lt_of_le hs' hmd using 1
    dsimp [WCell]
    congr 1
    ring

/-- Both trace errors for the actual U cell use the same terminal scale,
with the nonnegative left phase recording its selected terminal band. -/
theorem fixedU_cell_error {q : ℤ} {x eta : ℝ} {m i : ℕ} (hq : 4≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 11≤m) (hi : i≤1)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hz : x^(m+i+1)*rightPhase q x m≤2*(q:ℝ)) :
    |(run x (1,1) (fixedU q m i)).2-
      ((UCell q i eta).v-(UCell q i eta).slope*centralU q x m)|<
        2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) ∧
    |(run x (1,1) (fixedU q m i)).1+(run x (1,1) (fixedU q m i)).2-
      ((UCell q i eta).s-(UCell q i eta).slope*centralU q x m)|<
        2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) := by
  obtain ⟨hv,hs'⟩ := fixedU_error hq hx hxq hm hi ht hz
  have hd := phase_displacement hq hx hxq.le hs
  have hmd : 2*(m:ℝ)*((q:ℝ)-x)≤2*(m:ℝ)/(2*((q:ℝ)-1/2)^(m-1)) := by
    calc
      _ ≤ 2*(m:ℝ)*(1/(2*((q:ℝ)-1/2)^(m-1))) := mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ)≤2*m)
      _ = _ := by ring
  constructor
  · convert lt_of_lt_of_le hv hmd using 1
    dsimp [UCell]
    congr 1
    ring
  · convert lt_of_lt_of_le hs' hmd using 1
    dsimp [UCell]
    congr 1
    ring

end ArithmeticTopology.PronicLowFixedScale
#print axioms ArithmeticTopology.PronicLowFixedScale.phase_displacement
#print axioms ArithmeticTopology.PronicLowFixedScale.fixedW_cell_error
#print axioms ArithmeticTopology.PronicLowFixedScale.fixedU_cell_error
