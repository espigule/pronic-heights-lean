import ArithmeticTopology.LowQChainCover6
import ArithmeticTopology.PronicLowGuardFixedCapture
import ArithmeticTopology.PronicNegativeCapture
import ArithmeticTopology.PronicNegativeAllowance
import ArithmeticTopology.PronicLowReturnSuffix
import ArithmeticTopology.PronicPhasePartition

noncomputable section
namespace ArithmeticTopology.PronicLowChainInterior
open PronicFixedCells PronicCentralWords PronicOuterWords PronicFixedCoordinates
open LowQGuardCells LowQChainCover LowQEndpointGuards
set_option maxHeartbeats 2400000

theorem q6_left {x:ℝ} {m:ℕ} (hx:(6:ℝ)-1/2≤x) (hxq:x<6) (hm:11≤m)
    (hs:0≤leftPhase 6 x m) (_ht:0≤rightPhase 6 x m)
    (hl:-(6:ℝ)^3*PronicLowOuterThresholds.Wlo 6≤T 6 x m) (hr:T 6 x m≤0) :
    (x:ℂ)∈interior (coreClosure (6*(6-1))) := by
  obtain ⟨i,hi0,hi1,hc,hdom⟩ := LowQChainCover.q6_left hl hr
  have hT : T 6 x m = -centralW 6 x m := (PronicPhasePartition.central_coordinates 6 x m).1
  interval_cases i
  · change Inside 6 q6c1 (T 6 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=6) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((6:ℝ)-1/2)^10))≤(5120000/25937424601:ℝ))
    · simpa only [q6c1,hT] using hc
  · change Inside 6 q6c2 (T 6 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=6) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((6:ℝ)-1/2)^10))≤(5120000/25937424601:ℝ))
    · simpa only [q6c2,hT] using hc
  · change Inside 6 q6c3 (T 6 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=6) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((6:ℝ)-1/2)^10)≤(512000/25937424601:ℝ)) hc
  · change Inside 6 q6c4 (T 6 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=6) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((6:ℝ)-1/2)^10)≤(512000/25937424601:ℝ)) hc
  · change Inside 6 q6c5 (T 6 x m) at hc
    have hwide : -(2:ℝ)/3≤T 6 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=6) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (17408/25937424601) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(6:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q6c5,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 6 q6c6 (T 6 x m) at hc
    have hwide : -(2:ℝ)/3≤T 6 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=6) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (24320/25937424601) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(6:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q6c6,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 6 q6c7 (T 6 x m) at hc
    have hwide : -(2:ℝ)/3≤T 6 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=6) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (24320/25937424601) ([21]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(6:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q6c7,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 6 q6c8 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_8.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (136704/25937424601) ([-21, -24]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c8] using hc
  · change Inside 6 q6c9 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_9.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (477696/25937424601) ([-21, -24, -30]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c9] using hc
  · change Inside 6 q6c10 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_10.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (477696/25937424601) ([-21, -25, -19]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c10] using hc
  · change Inside 6 q6c11 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_11.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (136704/25937424601) ([-21, -25]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c11] using hc
  · change Inside 6 q6c12 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_12.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (136704/25937424601) ([-21]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c12] using hc
  · change Inside 6 q6c13 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_13.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (136704/25937424601) ([-21, -30]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c13] using hc
  · change Inside 6 q6c14 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_14.trans hc.1).le
    apply PronicLowCentralCapture.Phi_cell_interior (q:=6) (k:=1) (by norm_num) (by norm_num) (by norm_num) hx (by omega) hhalf hr (24320/25937424601) ([26]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=38) (B:=5) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      calc
        _ = (38+5*(m:ℝ))/(2*((6:ℝ)-1/2)^(m-1)) := by ring
        _ ≤ (38+5*(11:ℝ))/(2*((6:ℝ)-1/2)^(11-1)) := ha
        _ ≤ _ := by norm_num
    · simpa only [q6c14,LowQGuardCells.R,PronicCentralCells.Phi,PronicCentralCells.basePhi,pow_zero,mul_one,List.map_cons,List.map_nil,Int.cast_one,Int.cast_ofNat] using hc
  · change Inside 6 q6c15 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_15.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (136704/25937424601) ([-22]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c15] using hc
  · change Inside 6 q6c16 (T 6 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 6 x m := (q6_half_16.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=6) (by norm_num) hx (by omega) hhalf hr (136704/25937424601) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(6:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q6c16] using hc

theorem q6_right {x:ℝ} {m:ℕ} (hx:(6:ℝ)-1/2≤x) (hxq:x<6) (hm:11≤m)
    (hs:0≤leftPhase 6 x m) (ht:0≤rightPhase 6 x m)
    (hl:0≤centralU 6 x m) (hr:centralU 6 x m≤(6:ℝ)^3*PronicLowOuterThresholds.Ulo 6) :
    (x:ℂ)∈interior (coreClosure (6*(6-1))) := by
  obtain ⟨i,hi0,hi1,hc⟩ := LowQChainCover.q6_right hl hr
  interval_cases i
  · change Inside 6 q6c16 (centralU 6 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=6) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((6:ℝ)-1/2)^10)≤(136704/25937424601:ℝ))
    · simpa only [q6c16,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 6 q6c17 (centralU 6 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=6) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((6:ℝ)-1/2)^10)≤(512000/25937424601:ℝ))
    · simpa only [q6c17,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 6 q6c18 (centralU 6 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=6) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((6:ℝ)-1/2)^10))≤(5120000/25937424601:ℝ))
    · exact hc
  · change Inside 6 q6c19 (centralU 6 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=6) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((6:ℝ)-1/2)^10))≤(5120000/25937424601:ℝ))
    · exact hc

end ArithmeticTopology.PronicLowChainInterior
#print axioms ArithmeticTopology.PronicLowChainInterior.q6_left
#print axioms ArithmeticTopology.PronicLowChainInterior.q6_right
