import ArithmeticTopology.LowQChainCover4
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

theorem q4_left {x:ℝ} {m:ℕ} (hx:(4:ℝ)-1/2≤x) (hxq:x<4) (hm:11≤m)
    (hs:0≤leftPhase 4 x m) (_ht:0≤rightPhase 4 x m)
    (hl:-(4:ℝ)^3*PronicLowOuterThresholds.Wlo 4≤T 4 x m) (hr:T 4 x m≤0) :
    (x:ℂ)∈interior (coreClosure (4*(4-1))) := by
  obtain ⟨i,hi0,hi1,hc,hdom⟩ := LowQChainCover.q4_left hl hr
  have hT : T 4 x m = -centralW 4 x m := (PronicPhasePartition.central_coordinates 4 x m).1
  interval_cases i
  · change Inside 4 q4c1 (T 4 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=4) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((4:ℝ)-1/2)^10))≤(5120000/282475249:ℝ))
    · simpa only [q4c1,hT] using hc
  · change Inside 4 q4c2 (T 4 x m) at hc
    apply PronicNegativeCapture.W_cell_interior (q:=4) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((4:ℝ)-1/2)^10))≤(5120000/282475249:ℝ))
    · simpa only [q4c2,hT] using hc
  · change Inside 4 q4c3 (T 4 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=4) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((4:ℝ)-1/2)^10)≤(512000/282475249:ℝ)) hc
  · change Inside 4 q4c4 (T 4 x m) at hc
    exact PronicLowGuardFixedCapture.W_cell_interior (q:=4) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs (by norm_num : 200/(2*((4:ℝ)-1/2)^10)≤(512000/282475249:ℝ)) hc
  · change Inside 4 q4c5 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (26112/282475249) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c5,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c6 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (26112/282475249) ([9]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c6,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c7 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (26112/282475249) ([9, 5]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c7,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c8 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (26112/282475249) ([8, 12]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c8,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c9 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=1) (by norm_num) (by simp) hx (by omega) hwide hr (26112/282475249) ([8]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c9,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c10 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (36480/282475249) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c10,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c11 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (36480/282475249) ([9]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c11,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c12 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (36480/282475249) ([9, 5]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c12,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c13 (T 4 x m) at hc
    have hwide : -(2:ℝ)/3≤T 4 x m := by rcases hdom with hi|hi; omega; exact hi.le
    apply PronicLowReturnSuffix.cell_interior (q:=4) (ell:=0) (by norm_num) (by simp) hx (by omega) hwide hr (36480/282475249) ([8]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · exact (PronicLowReturnSuffix.allowance (q:=(4:ℝ)) (by norm_num) hm).trans (by norm_num)
    · simpa only [q4c13,List.map_cons,List.map_nil,Int.cast_ofNat] using hc
  · change Inside 4 q4c14 (T 4 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 4 x m := (q4_half_14.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=4) (by norm_num) hx (by omega) hhalf hr (136704/282475249) ([-7, -7]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(4:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q4c14] using hc
  · change Inside 4 q4c15 (T 4 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 4 x m := (q4_half_15.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=4) (by norm_num) hx (by omega) hhalf hr (136704/282475249) ([-7]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(4:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q4c15] using hc
  · change Inside 4 q4c16 (T 4 x m) at hc
    have hhalf : -(1:ℝ)/2≤T 4 x m := (q4_half_16.trans hc.1).le
    apply PronicLowCentralCapture.P_cell_interior (q:=4) (by norm_num) hx (by omega) hhalf hr (136704/282475249) ([]:List ℤ) (by norm_num) (by norm_num [PronicParabolicWords.h])
    · have ha := PronicScaleComparison.affine_depth_bound (ρ:=(4:ℝ)-1/2) (A:=120) (B:=3) (by norm_num) (by norm_num) (by norm_num) (k:=11) (by omega) hm
      norm_num at ha ⊢
      exact ha.trans (by norm_num)
    · simpa [q4c16] using hc

theorem q4_right {x:ℝ} {m:ℕ} (hx:(4:ℝ)-1/2≤x) (hxq:x<4) (hm:11≤m)
    (hs:0≤leftPhase 4 x m) (ht:0≤rightPhase 4 x m)
    (hl:0≤centralU 4 x m) (hr:centralU 4 x m≤(4:ℝ)^3*PronicLowOuterThresholds.Ulo 4) :
    (x:ℂ)∈interior (coreClosure (4*(4-1))) := by
  obtain ⟨i,hi0,hi1,hc⟩ := LowQChainCover.q4_right hl hr
  interval_cases i
  · change Inside 4 q4c16 (centralU 4 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=4) (i:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((4:ℝ)-1/2)^10)≤(136704/282475249:ℝ))
    · simpa only [q4c16,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 4 q4c17 (centralU 4 x m) at hc
    apply PronicLowGuardFixedCapture.U_cell_interior (q:=4) (i:=0) (by norm_num) (by norm_num) hx hxq hm (by norm_num) hs ht (by norm_num : 200/(2*((4:ℝ)-1/2)^10)≤(512000/282475249:ℝ))
    · simpa only [q4c17,LowQGuardCells.U,LowQGuardCells.inverseIter,PronicCentralCells.P,PronicCentralCells.evolve,List.foldl_nil] using hc
  · change Inside 4 q4c18 (centralU 4 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=4) (k:=1) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((4:ℝ)-1/2)^10))≤(5120000/282475249:ℝ))
    · exact hc
  · change Inside 4 q4c19 (centralU 4 x m) at hc
    apply PronicNegativeCapture.U_cell_interior (q:=4) (k:=2) (by norm_num) (by norm_num) hx hxq hm (by norm_num) (by norm_num) hs ht
    · exact PronicNegativeAllowance.allowance (by norm_num) (by norm_num) hm (by norm_num) (by norm_num : 10000*(1/(2*((4:ℝ)-1/2)^10))≤(5120000/282475249:ℝ))
    · exact hc

end ArithmeticTopology.PronicLowChainInterior
#print axioms ArithmeticTopology.PronicLowChainInterior.q4_left
#print axioms ArithmeticTopology.PronicLowChainInterior.q4_right
