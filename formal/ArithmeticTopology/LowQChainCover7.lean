import ArithmeticTopology.LowQGuards7
import ArithmeticTopology.LowQEndpointGuards
import ArithmeticTopology.StrictCellChains

noncomputable section
namespace ArithmeticTopology.LowQChainCover
open PronicFixedCells LowQGuardCells LowQGuards LowQEndpointGuards StrictCellChains
set_option maxHeartbeats 0

def cells7  :  ℕ  →  Cell
  | 0  =>  q7c0
  | 1  =>  q7c1
  | 2  =>  q7c2
  | 3  =>  q7c3
  | 4  =>  q7c4
  | 5  =>  q7c5
  | 6  =>  q7c6
  | 7  =>  q7c7
  | 8  =>  q7c8
  | 9  =>  q7c9
  | 10  =>  q7c10
  | 11  =>  q7c11
  | 12  =>  q7c12
  | 13  =>  q7c13
  | 14  =>  q7c14
  | 15  =>  q7c15
  | 16  =>  q7c16
  | 17  =>  q7c17
  | _  =>  q7c18

private theorem q7_links {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < 17)  : 
    Linked 7 (cells7 i) (cells7 (i+1))  := by
  interval_cases i
  · exact ⟨q7_link1_lowerV_upperV,q7_link1_lowerV_upperS,q7_link1_lowerS_upperV,q7_link1_lowerS_upperS⟩
  · exact ⟨q7_link2_lowerV_upperV,q7_link2_lowerV_upperS,q7_link2_lowerS_upperV,q7_link2_lowerS_upperS⟩
  · exact ⟨q7_link3_lowerV_upperV,q7_link3_lowerV_upperS,q7_link3_lowerS_upperV,q7_link3_lowerS_upperS⟩
  · exact ⟨q7_link4_lowerV_upperV,q7_link4_lowerV_upperS,q7_link4_lowerS_upperV,q7_link4_lowerS_upperS⟩
  · exact ⟨q7_link5_lowerV_upperV,q7_link5_lowerV_upperS,q7_link5_lowerS_upperV,q7_link5_lowerS_upperS⟩
  · exact ⟨q7_link6_lowerV_upperV,q7_link6_lowerV_upperS,q7_link6_lowerS_upperV,q7_link6_lowerS_upperS⟩
  · exact ⟨q7_link7_lowerV_upperV,q7_link7_lowerV_upperS,q7_link7_lowerS_upperV,q7_link7_lowerS_upperS⟩
  · exact ⟨q7_link8_lowerV_upperV,q7_link8_lowerV_upperS,q7_link8_lowerS_upperV,q7_link8_lowerS_upperS⟩
  · exact ⟨q7_link9_lowerV_upperV,q7_link9_lowerV_upperS,q7_link9_lowerS_upperV,q7_link9_lowerS_upperS⟩
  · exact ⟨q7_link10_lowerV_upperV,q7_link10_lowerV_upperS,q7_link10_lowerS_upperV,q7_link10_lowerS_upperS⟩
  · exact ⟨q7_link11_lowerV_upperV,q7_link11_lowerV_upperS,q7_link11_lowerS_upperV,q7_link11_lowerS_upperS⟩
  · exact ⟨q7_link12_lowerV_upperV,q7_link12_lowerV_upperS,q7_link12_lowerS_upperV,q7_link12_lowerS_upperS⟩
  · exact ⟨q7_link13_lowerV_upperV,q7_link13_lowerV_upperS,q7_link13_lowerS_upperV,q7_link13_lowerS_upperS⟩
  · exact ⟨q7_link14_lowerV_upperV,q7_link14_lowerV_upperS,q7_link14_lowerS_upperV,q7_link14_lowerS_upperS⟩
  · exact ⟨q7_link15_lowerV_upperV,q7_link15_lowerV_upperS,q7_link15_lowerS_upperV,q7_link15_lowerS_upperS⟩
  · exact ⟨q7_link16_lowerV_upperV,q7_link16_lowerV_upperS,q7_link16_lowerS_upperV,q7_link16_lowerS_upperS⟩

/-- The left finite chain covers up to the central origin, with the return-domain restriction. -/
theorem q7_left {T : ℝ} (hlo : -(7 : ℝ)^3*PronicLowOuterThresholds.Wlo 7 ≤ T) (hhi : T ≤ 0)  : 
     ∃ i : ℕ,1 ≤ i  ∧  i ≤ 14  ∧  Inside 7 (cells7 i) T  ∧  (i ≤ 4  ∨  -2/3 < T)  := by
  have hf : LowerReady 7 (cells7 1) T  :=
    ⟨q7_left_lowerV.trans_le hlo,q7_left_lowerS.trans_le hlo⟩
  by_cases hT : T ≤ -2/3
  · have hl : UpperReady 7 (cells7 4) T  :=
      ⟨hT.trans_lt q7_return_domain_upperV,hT.trans_lt q7_return_domain_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells7 (i+1)) 3 hf hl
      (fun i hi => q7_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inl (by omega)⟩
  · have hl : UpperReady 7 (cells7 14) T  :=
      ⟨hhi.trans_lt q7_middle_upperV,hhi.trans_lt q7_middle_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells7 (i+1)) 13 hf hl
      (fun i hi => q7_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inr (lt_of_not_ge hT)⟩

/-- The right finite chain reaches the variable-layer threshold. -/
theorem q7_right {T : ℝ} (hlo : 0 ≤ T) (hhi : T ≤ (7 : ℝ)^3*PronicLowOuterThresholds.Ulo 7)  : 
     ∃ i : ℕ,14 ≤ i  ∧  i ≤ 17  ∧  Inside 7 (cells7 i) T  := by
  have hf : LowerReady 7 (cells7 14) T  :=
    ⟨q7_middle_lowerV.trans_le hlo,q7_middle_lowerS.trans_le hlo⟩
  have hl : UpperReady 7 (cells7 17) T  :=
    ⟨hhi.trans_lt q7_right_upperV,hhi.trans_lt q7_right_upperS⟩
  obtain ⟨i,hi,hc⟩  := cover (fun i => cells7 (i+14)) 3 hf hl
    (fun i hi => q7_links (by omega) (by omega))
  exact ⟨i+14,by omega,by omega,hc⟩

end ArithmeticTopology.LowQChainCover
#print axioms ArithmeticTopology.LowQChainCover.q7_left
#print axioms ArithmeticTopology.LowQChainCover.q7_right
