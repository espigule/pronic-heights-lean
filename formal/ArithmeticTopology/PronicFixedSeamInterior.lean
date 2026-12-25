import ArithmeticTopology.PronicFixedCellCapture
import ArithmeticTopology.FixedSeamCover
import ArithmeticTopology.PronicReturnCellCapture

noncomputable section
namespace ArithmeticTopology.PronicFixedSeamInterior
open PronicFixedCells PronicFixedCoordinates PronicOuterWords PronicCentralWords

private theorem allowance {q : ℝ} {m : ℕ} (hq : 8≤q) (hm : 4≤m) :
    (m:ℝ)/(2*(q-1/2)^(m-1))≤4*D4 q := by
  simpa only [D4,div_eq_mul_inv,one_mul] using
    (PronicScaleBounds.scale_four_bounds (by linarith : 2≤q-1/2) hm).2.1

/-- The full left fixed-seam region enters the actual pronic core. -/
theorem left_interior {q : ℤ} {x : ℝ} {m : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 4≤m)
    (hs : 0≤leftPhase q x m)
    (hlo : WTarget q≤T q x m) (hhi : T q x m≤-1/2) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (q:ℝ)≠0 := by linarith
  have ha : (q:ℝ)-1≠0 := by linarith
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  have hD : 0≤D4 q := by unfold D4; positivity
  have he := allowance hqR hm
  have hT : T q x m = -centralW q x m := by
    dsimp [T,centralW,leftPhase]; ring
  rcases FixedSeamCover.left_cover hqR hlo hhi with hW2|hW1|⟨hr,hR1|hR0⟩
  · apply PronicFixedCellCapture.W_cell_interior hq hx hxq hm (i:=0) (by omega) hs ?_
      (by simpa only [←hT,W2] using hW2)
    convert he using 1
    field_simp [ha]
    ring
  · apply PronicFixedCellCapture.W_cell_interior hq hx hxq hm (i:=1) (by omega) hs ?_
      (by simpa only [←hT,W1] using hW1)
    convert he using 1
    field_simp [ha,hq0]
    ring
  · apply PronicReturnCellCapture.large_cell_interior hq hx hm (ell:=1) (Or.inr rfl)
      hr.le (by linarith) ?_ hR1
    have hbound : (m:ℝ)/(2*((q:ℝ)-1/2)^(m-1))≤15*D4 q := by linarith
    convert hbound using 1
    field_simp [hq0]
  · apply PronicReturnCellCapture.large_cell_interior hq hx hm (ell:=0) (Or.inl rfl)
      hr.le (by linarith) ?_ hR0
    have hbound : (m:ℝ)/(2*((q:ℝ)-1/2)^(m-1))≤16*D4 q := by linarith
    convert hbound using 1
    field_simp [hq0]

/-- The full right fixed-seam region enters the actual pronic core. -/
theorem right_interior {q : ℤ} {x : ℝ} {m : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x<q) (hm : 4≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hlo : 0≤centralU q x m) (hhi : centralU q x m≤UTarget q) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (q:ℝ)≠0 := by linarith
  have ha : (q:ℝ)-1≠0 := by linarith
  have he := allowance hqR hm
  rcases FixedSeamCover.right_cover hqR hlo hhi with hP|hU
  · apply PronicFixedCellCapture.U_cell_interior hq hx hxq hm (i:=1) (by omega) hs ht ?_
      (by simpa only [P] using hP)
    convert he using 1
    field_simp [ha,hq0]
    ring
  · apply PronicFixedCellCapture.U_cell_interior hq hx hxq hm (i:=0) (by omega) hs ht ?_
      (by simpa only [U1] using hU)
    convert he using 1
    field_simp [ha]
    ring
end ArithmeticTopology.PronicFixedSeamInterior
#print axioms ArithmeticTopology.PronicFixedSeamInterior.left_interior
#print axioms ArithmeticTopology.PronicFixedSeamInterior.right_interior
