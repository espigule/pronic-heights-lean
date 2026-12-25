import ArithmeticTopology.LowQChainCover7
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

theorem q7_left {x:ℝ} {m:ℕ} (hx:(7:ℝ)-1/2≤x) (hxq:x<7) (hm:11≤m)
    (hs:0≤leftPhase 7 x m) (_ht:0≤rightPhase 7 x m)
    (hl:-(7:ℝ)^3*PronicLowOuterThresholds.Wlo 7≤T 7 x m) (hr:T 7 x m≤0) :
    (x:ℂ)∈interior (coreClosure (7*(7-1))) := by
  obtain ⟨i,hi0,hi1,hc,hdom⟩ := LowQChainCover.q7_left hl hr
  have hT : T 7 x m = -centralW 7 x m := (PronicPhasePartition.central_coordinates 7 x m).1
  interval_cases i
  · change Inside 7 q7c1 (T 7 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=7) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((7:ℝ)-1/2)^10))≤(5120000/137858491849:ℝ))
    · simpa only [q7c1,hT] using hc
  · change Inside 7 q7c2 (T 7 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=7) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((7:ℝ)-1/2)^10))≤(5120000/137858491849:ℝ))
    · simpa only [q7c2,hT] using hc
  · change Inside 7 q7c3 (T 7 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=7) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((7:ℝ)-1/2)^10)≤(512000/137858491849:ℝ)) hc
  · change Inside 7 q7c4 (T 7 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=7) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((7:ℝ)-1/2)^10)≤(512000/137858491849:ℝ)) hc
  · change Inside 7 q7c5 (T 7 x m) at hc
    have hwide : -(2:ℝ)/3≤T 7 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=7) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (104448/965009442943) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(7:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q7c5,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 7 q7c6 (T 7 x m) at hc
    have hwide : -(2:ℝ)/3≤T 7 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=7) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (145920/965009442943) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(7:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q7c6,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 7 q7c7 (T 7 x m) at hc
    have hwide : -(2:ℝ)/3≤T 7 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=7) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (145920/965009442943) ([30]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(7:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q7c7,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 7 q7c8 (T 7 x m) at hc
    have hwide : -(2:ℝ)/3≤T 7 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=7) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (145920/965009442943) ([29]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(7:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q7c8,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 7 q7c9 (T 7 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 7 x m := (q7_half_9.trans hc.1).le
    apply PronicLowCentralCapture.Phi_cell_interior (q:=7) (k:=1) (by norm_num) (by norm_num) (by norm_num) hx (by omega) hhalf hr (145920/965009442943) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(7:ℝ)-1/2) (A:=38) (B:=5) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      calc
        _ = (38+5*(m:ℝ))/(2*((7:ℝ)-1/2)^(m-1)) := by ring
        _ ≤ (38+5*(11:ℝ))/(2*((7:ℝ)-1/2)^(11-1)) := ha
        _ ≤ _ := by norm_num
    · simpa only [q7c9,LowQGuardCells.R,PronicCentralCells.Phi,PronicCentralCells.basePhi,pow_zero,mul_one,List.map_cons,List.map_nil,Int.cast_one,Int.cast_ofNat] using hc
  · change Inside 7 q7c10 (T 7 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 7 x m := (q7_half_10.trans hc.1).le
    apply PronicLowCentralCapture.Phi_cell_interior (q:=7) (k:=1) (by norm_num) (by norm_num) (by norm_num) hx (by omega) hhalf hr (145920/965009442943) ([37]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(7:ℝ)-1/2) (A:=38) (B:=5) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      calc
        _ = (38+5*(m:ℝ))/(2*((7:ℝ)-1/2)^(m-1)) := by ring
        _ ≤ (38+5*(11:ℝ))/(2*((7:ℝ)-1/2)^(11-1)) := ha
        _ ≤ _ := by norm_num
    · simpa only [q7c10,LowQGuardCells.R,PronicCentralCells.Phi,PronicCentralCells.basePhi,pow_zero,mul_one,List.map_cons,List.map_nil,Int.cast_one,Int.cast_ofNat] using hc
  · change Inside 7 q7c11 (T 7 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 7 x m := (q7_half_11.trans hc.1).le
    apply PronicLowCentralCapture.Phi_cell_interior (q:=7) (k:=1) (by norm_num) (by norm_num) (by norm_num) hx (by omega) hhalf hr (145920/965009442943) ([36]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(7:ℝ)-1/2) (A:=38) (B:=5) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      calc
        _ = (38+5*(m:ℝ))/(2*((7:ℝ)-1/2)^(m-1)) := by ring
        _ ≤ (38+5*(11:ℝ))/(2*((7:ℝ)-1/2)^(11-1)) := ha
        _ ≤ _ := by norm_num
    · simpa only [q7c11,LowQGuardCells.R,PronicCentralCells.Phi,PronicCentralCells.basePhi,pow_zero,mul_one,List.map_cons,List.map_nil,Int.cast_one,Int.cast_ofNat] using hc
  · change Inside 7 q7c12 (T 7 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 7 x m := (q7_half_12.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=7) (by norm_num) hx (by omega) hhalf hr (136704/137858491849) ([-32, -30]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(7:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q7c12] using hc
  · change Inside 7 q7c13 (T 7 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 7 x m := (q7_half_13.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=7) (by norm_num) hx (by omega) hhalf hr (136704/137858491849) ([-32]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(7:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q7c13] using hc
  · change Inside 7 q7c14 (T 7 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 7 x m := (q7_half_14.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=7) (by norm_num) hx (by omega) hhalf hr (136704/137858491849) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(7:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q7c14] using hc

theorem q7_right {x:ℝ} {m:ℕ} (hx:(7:ℝ)-1/2≤x) (hxq:x<7) (hm:11≤m)
    (hs:0≤leftPhase 7 x m) (ht:0≤rightPhase 7 x m)
    (hl:0≤centralU 7 x m) (hr:centralU 7 x m≤(7:ℝ)^3*PronicLowOuterThresholds.Ulo 7) :
    (x:ℂ)∈interior (coreClosure (7*(7-1))) := by
  obtain ⟨i,hi0,hi1,hc⟩ := LowQChainCover.q7_right hl hr
  interval_cases i
  · change Inside 7 q7c14 (centralU 7 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=7) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((7:ℝ)-1/2)^10)≤(136704/137858491849:ℝ))
    · simpa only [q7c14,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 7 q7c15 (centralU 7 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=7) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((7:ℝ)-1/2)^10)≤(512000/137858491849:ℝ))
    · simpa only [q7c15,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 7 q7c16 (centralU 7 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=7) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((7:ℝ)-1/2)^10))≤(5120000/137858491849:ℝ))
    · exact hc
  · change Inside 7 q7c17 (centralU 7 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=7) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((7:ℝ)-1/2)^10))≤(5120000/137858491849:ℝ))
    · exact hc

end ArithmeticTopology.PronicLowChainInterior
#print axioms ArithmeticTopology.PronicLowChainInterior.q7_left
#print axioms ArithmeticTopology.PronicLowChainInterior.q7_right
