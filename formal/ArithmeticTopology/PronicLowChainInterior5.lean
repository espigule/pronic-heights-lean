import ArithmeticTopology.LowQChainCover5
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

theorem q5_left {x:ℝ} {m:ℕ} (hx:(5:ℝ)-1/2≤x) (hxq:x<5) (hm:11≤m)
    (hs:0≤leftPhase 5 x m) (_ht:0≤rightPhase 5 x m)
    (hl:-(5:ℝ)^3*PronicLowOuterThresholds.Wlo 5≤T 5 x m) (hr:T 5 x m≤0) :
    (x:ℂ)∈interior (coreClosure (5*(5-1))) := by
  obtain ⟨i,hi0,hi1,hc,hdom⟩ := LowQChainCover.q5_left hl hr
  have hT : T 5 x m = -centralW 5 x m := (PronicPhasePartition.central_coordinates 5 x m).1
  interval_cases i
  · change Inside 5 q5c1 (T 5 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=5) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((5:ℝ)-1/2)^10))≤(5120000/3486784401:ℝ))
    · simpa only [q5c1,hT] using hc
  · change Inside 5 q5c2 (T 5 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=5) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((5:ℝ)-1/2)^10))≤(5120000/3486784401:ℝ))
    · simpa only [q5c2,hT] using hc
  · change Inside 5 q5c3 (T 5 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=5) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((5:ℝ)-1/2)^10)≤(512000/3486784401:ℝ)) hc
  · change Inside 5 q5c4 (T 5 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=5) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((5:ℝ)-1/2)^10)≤(512000/3486784401:ℝ)) hc
  · change Inside 5 q5c5 (T 5 x m) at hc
    have hwide : -(2:ℝ)/3≤T 5 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=5) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (34816/5811307335) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(5:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q5c5,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 5 q5c6 (T 5 x m) at hc
    have hwide : -(2:ℝ)/3≤T 5 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=5) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (9728/1162261467) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(5:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q5c6,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 5 q5c7 (T 5 x m) at hc
    have hwide : -(2:ℝ)/3≤T 5 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=5) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (9728/1162261467) ([14]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(5:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q5c7,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 5 q5c8 (T 5 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 5 x m := (q5_half_8.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=5) (by norm_num) hx (by omega) hhalf hr (45568/1162261467) ([-13, -14]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(5:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q5c8] using hc
  · change Inside 5 q5c9 (T 5 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 5 x m := (q5_half_9.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=5) (by norm_num) hx (by omega) hhalf hr (159232/1162261467) ([-13, -14, -20]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(5:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q5c9] using hc
  · change Inside 5 q5c10 (T 5 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 5 x m := (q5_half_10.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=5) (by norm_num) hx (by omega) hhalf hr (159232/1162261467) ([-13, -15, -11]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(5:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q5c10] using hc
  · change Inside 5 q5c11 (T 5 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 5 x m := (q5_half_11.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=5) (by norm_num) hx (by omega) hhalf hr (45568/1162261467) ([-13, -15]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(5:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q5c11] using hc
  · change Inside 5 q5c12 (T 5 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 5 x m := (q5_half_12.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=5) (by norm_num) hx (by omega) hhalf hr (45568/1162261467) ([-13]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(5:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q5c12] using hc
  · change Inside 5 q5c13 (T 5 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 5 x m := (q5_half_13.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=5) (by norm_num) hx (by omega) hhalf hr (45568/1162261467) ([-14]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(5:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q5c13] using hc
  · change Inside 5 q5c14 (T 5 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 5 x m := (q5_half_14.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=5) (by norm_num) hx (by omega) hhalf hr (45568/1162261467) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(5:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q5c14] using hc

theorem q5_right {x:ℝ} {m:ℕ} (hx:(5:ℝ)-1/2≤x) (hxq:x<5) (hm:11≤m)
    (hs:0≤leftPhase 5 x m) (ht:0≤rightPhase 5 x m)
    (hl:0≤centralU 5 x m) (hr:centralU 5 x m≤(5:ℝ)^3*PronicLowOuterThresholds.Ulo 5) :
    (x:ℂ)∈interior (coreClosure (5*(5-1))) := by
  obtain ⟨i,hi0,hi1,hc⟩ := LowQChainCover.q5_right hl hr
  interval_cases i
  · change Inside 5 q5c14 (centralU 5 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=5) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((5:ℝ)-1/2)^10)≤(45568/1162261467:ℝ))
    · simpa only [q5c14,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 5 q5c15 (centralU 5 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=5) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((5:ℝ)-1/2)^10)≤(512000/3486784401:ℝ))
    · simpa only [q5c15,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 5 q5c16 (centralU 5 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=5) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((5:ℝ)-1/2)^10))≤(5120000/3486784401:ℝ))
    · exact hc
  · change Inside 5 q5c17 (centralU 5 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=5) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((5:ℝ)-1/2)^10))≤(5120000/3486784401:ℝ))
    · exact hc

end ArithmeticTopology.PronicLowChainInterior
#print axioms ArithmeticTopology.PronicLowChainInterior.q5_left
#print axioms ArithmeticTopology.PronicLowChainInterior.q5_right
