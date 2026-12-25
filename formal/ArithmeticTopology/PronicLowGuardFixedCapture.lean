import ArithmeticTopology.PronicLowFixedCellCapture
import ArithmeticTopology.LowQGuardCells
import ArithmeticTopology.PronicScaleComparison
import ArithmeticTopology.PronicCentralWords

set_option maxHeartbeats 1400000
noncomputable section
namespace ArithmeticTopology.PronicLowGuardFixedCapture
open PronicFixedCells PronicFixedLayerDrift PronicFixedCoordinates PronicOuterWords
open PronicCentralCells PronicCentralWords

theorem W_coordinates {q eta : ℝ} {i : ℕ} (hq : q≠0) (ha : q-1≠0) (hi : i≤1) :
    LowQGuardCells.W q (2-i) eta=WCell q i eta := by
  have hi' : i=0 ∨ i=1 := by omega
  rcases hi' with rfl|rfl
  all_goals
    dsimp [LowQGuardCells.W,LowQGuardCells.U,LowQGuardCells.inverseIter,
      LowQGuardCells.inverseB,baseP,traceStep,WCell,layerV,layerS]
    congr 1 <;> field_simp [hq,ha] <;> ring

theorem U_coordinates {q eta : ℝ} {i : ℕ} (hq : q≠0) (ha : q-1≠0) (hi : i≤1) :
    LowQGuardCells.U q (1-i) eta=UCell q i eta := by
  have hi' : i=0 ∨ i=1 := by omega
  rcases hi' with rfl|rfl
  all_goals
    dsimp [LowQGuardCells.U,LowQGuardCells.inverseIter,
      LowQGuardCells.inverseB,baseP,UCell,layerV,layerS]
    congr 1 <;> field_simp [hq,ha] <;> ring

private theorem allowance {q eta : ℝ} {m i : ℕ} (hq : 4≤q) (hq7 : q≤7)
    (hm : 11≤m) (heta : 200/(2*(q-1/2)^10)≤eta) :
    2*(m:ℝ)/(2*(q-1/2)^(m-1))≤q^i/(q-1)*eta := by
  have hρ : 0<q-1/2 := by linarith
  have hq1 : 1≤q := by linarith
  have ha : 0<q-1 := by linarith
  have hD : 0≤1/(2*(q-1/2)^10) := by positivity
  have hdeep := (PronicScaleComparison.depth_bounds (by linarith : 2≤q-1/2) (by norm_num : 1≤11) hm).2
  norm_num only [Nat.cast_ofNat,show (11:ℕ)-1=10 by omega] at hdeep
  have hE : 2*(m:ℝ)/(2*(q-1/2)^(m-1))≤22/(2*(q-1/2)^10) := by
    convert mul_le_mul_of_nonneg_left hdeep (by norm_num : (0:ℝ)≤2) using 1 <;> ring
  have hqpow : 1≤q^i := one_le_pow₀ hq1
  have hslope : 1/6≤q^i/(q-1) := (le_div_iff₀ ha).mpr (by nlinarith)
  have he0 : 0≤eta := le_trans (by positivity) heta
  have hbound := mul_le_mul_of_nonneg_right hslope he0
  have hlow : 22/(2*(q-1/2)^10)≤(1/6:ℝ)*eta := by
    have hh : 22/(2*(q-1/2)^10)≤(1/6:ℝ)*(200/(2*(q-1/2)^10)) := by
      convert mul_le_mul_of_nonneg_right (show (22:ℝ)≤200/6 by norm_num) hD using 1 <;> ring
    exact hh.trans (mul_le_mul_of_nonneg_left heta (by norm_num))
  exact hE.trans (hlow.trans hbound)

theorem W_cell_interior {q : ℤ} {x eta : ℝ} {m i : ℕ}
    (hq : 4≤q) (hq7 : q≤7) (hx : (q:ℝ)-1/2≤x) (hxq : x<q)
    (hm : 11≤m) (hi : i≤1) (hs : 0≤leftPhase q x m)
    (heta : 200/(2*((q:ℝ)-1/2)^10)≤eta)
    (hc : Inside q (LowQGuardCells.W q (2-i) eta) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq7R : (q:ℝ)≤7 := by exact_mod_cast hq7
  rw [W_coordinates (by linarith) (by linarith) hi] at hc
  have hT : T q x m = -centralW q x m := by dsimp [T,centralW,leftPhase]; ring
  rw [hT] at hc
  exact PronicLowFixedCellCapture.W_cell_interior hq hx hxq hm hi hs
    (allowance hqR hq7R hm heta) hc

theorem U_cell_interior {q : ℤ} {x eta : ℝ} {m i : ℕ}
    (hq : 4≤q) (hq7 : q≤7) (hx : (q:ℝ)-1/2≤x) (hxq : x<q)
    (hm : 11≤m) (hi : i≤1) (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (heta : 200/(2*((q:ℝ)-1/2)^10)≤eta)
    (hc : Inside q (LowQGuardCells.U q (1-i) eta) (centralU q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq7R : (q:ℝ)≤7 := by exact_mod_cast hq7
  rw [U_coordinates (by linarith) (by linarith) hi] at hc
  exact PronicLowFixedCellCapture.U_cell_interior hq hx hxq hm hi hs ht
    (allowance hqR hq7R hm heta) hc
end ArithmeticTopology.PronicLowGuardFixedCapture
#print axioms ArithmeticTopology.PronicLowGuardFixedCapture.W_coordinates
#print axioms ArithmeticTopology.PronicLowGuardFixedCapture.U_coordinates
#print axioms ArithmeticTopology.PronicLowGuardFixedCapture.W_cell_interior
#print axioms ArithmeticTopology.PronicLowGuardFixedCapture.U_cell_interior
