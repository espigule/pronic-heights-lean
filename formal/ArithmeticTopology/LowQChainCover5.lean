import ArithmeticTopology.LowQGuards5
import ArithmeticTopology.LowQEndpointGuards
import ArithmeticTopology.StrictCellChains

noncomputable section
namespace ArithmeticTopology.LowQChainCover
open PronicFixedCells LowQGuardCells LowQGuards LowQEndpointGuards StrictCellChains
set_option maxHeartbeats 0

def cells5  :  ℕ  →  Cell
  | 0  =>  q5c0
  | 1  =>  q5c1
  | 2  =>  q5c2
  | 3  =>  q5c3
  | 4  =>  q5c4
  | 5  =>  q5c5
  | 6  =>  q5c6
  | 7  =>  q5c7
  | 8  =>  q5c8
  | 9  =>  q5c9
  | 10  =>  q5c10
  | 11  =>  q5c11
  | 12  =>  q5c12
  | 13  =>  q5c13
  | 14  =>  q5c14
  | 15  =>  q5c15
  | 16  =>  q5c16
  | 17  =>  q5c17
  | _  =>  q5c18

private theorem q5_links {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < 17)  : 
    Linked 5 (cells5 i) (cells5 (i+1))  := by
  interval_cases i
  · exact ⟨q5_link1_lowerV_upperV,q5_link1_lowerV_upperS,q5_link1_lowerS_upperV,q5_link1_lowerS_upperS⟩
  · exact ⟨q5_link2_lowerV_upperV,q5_link2_lowerV_upperS,q5_link2_lowerS_upperV,q5_link2_lowerS_upperS⟩
  · exact ⟨q5_link3_lowerV_upperV,q5_link3_lowerV_upperS,q5_link3_lowerS_upperV,q5_link3_lowerS_upperS⟩
  · exact ⟨q5_link4_lowerV_upperV,q5_link4_lowerV_upperS,q5_link4_lowerS_upperV,q5_link4_lowerS_upperS⟩
  · exact ⟨q5_link5_lowerV_upperV,q5_link5_lowerV_upperS,q5_link5_lowerS_upperV,q5_link5_lowerS_upperS⟩
  · exact ⟨q5_link6_lowerV_upperV,q5_link6_lowerV_upperS,q5_link6_lowerS_upperV,q5_link6_lowerS_upperS⟩
  · exact ⟨q5_link7_lowerV_upperV,q5_link7_lowerV_upperS,q5_link7_lowerS_upperV,q5_link7_lowerS_upperS⟩
  · exact ⟨q5_link8_lowerV_upperV,q5_link8_lowerV_upperS,q5_link8_lowerS_upperV,q5_link8_lowerS_upperS⟩
  · exact ⟨q5_link9_lowerV_upperV,q5_link9_lowerV_upperS,q5_link9_lowerS_upperV,q5_link9_lowerS_upperS⟩
  · exact ⟨q5_link10_lowerV_upperV,q5_link10_lowerV_upperS,q5_link10_lowerS_upperV,q5_link10_lowerS_upperS⟩
  · exact ⟨q5_link11_lowerV_upperV,q5_link11_lowerV_upperS,q5_link11_lowerS_upperV,q5_link11_lowerS_upperS⟩
  · exact ⟨q5_link12_lowerV_upperV,q5_link12_lowerV_upperS,q5_link12_lowerS_upperV,q5_link12_lowerS_upperS⟩
  · exact ⟨q5_link13_lowerV_upperV,q5_link13_lowerV_upperS,q5_link13_lowerS_upperV,q5_link13_lowerS_upperS⟩
  · exact ⟨q5_link14_lowerV_upperV,q5_link14_lowerV_upperS,q5_link14_lowerS_upperV,q5_link14_lowerS_upperS⟩
  · exact ⟨q5_link15_lowerV_upperV,q5_link15_lowerV_upperS,q5_link15_lowerS_upperV,q5_link15_lowerS_upperS⟩
  · exact ⟨q5_link16_lowerV_upperV,q5_link16_lowerV_upperS,q5_link16_lowerS_upperV,q5_link16_lowerS_upperS⟩

/-- The left finite chain covers up to the central origin, with the return-domain restriction. -/
theorem q5_left {T : ℝ} (hlo : -(5 : ℝ)^3*PronicLowOuterThresholds.Wlo 5 ≤ T) (hhi : T ≤ 0)  : 
     ∃ i : ℕ,1 ≤ i  ∧  i ≤ 14  ∧  Inside 5 (cells5 i) T  ∧  (i ≤ 4  ∨  -2/3 < T)  := by
  have hf : LowerReady 5 (cells5 1) T  :=
    ⟨q5_left_lowerV.trans_le hlo,q5_left_lowerS.trans_le hlo⟩
  by_cases hT : T ≤ -2/3
  · have hl : UpperReady 5 (cells5 4) T  :=
      ⟨hT.trans_lt q5_return_domain_upperV,hT.trans_lt q5_return_domain_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells5 (i+1)) 3 hf hl
      (fun i hi => q5_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inl (by omega)⟩
  · have hl : UpperReady 5 (cells5 14) T  :=
      ⟨hhi.trans_lt q5_middle_upperV,hhi.trans_lt q5_middle_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells5 (i+1)) 13 hf hl
      (fun i hi => q5_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inr (lt_of_not_ge hT)⟩

/-- The right finite chain reaches the variable-layer threshold. -/
theorem q5_right {T : ℝ} (hlo : 0 ≤ T) (hhi : T ≤ (5 : ℝ)^3*PronicLowOuterThresholds.Ulo 5)  : 
     ∃ i : ℕ,14 ≤ i  ∧  i ≤ 17  ∧  Inside 5 (cells5 i) T  := by
  have hf : LowerReady 5 (cells5 14) T  :=
    ⟨q5_middle_lowerV.trans_le hlo,q5_middle_lowerS.trans_le hlo⟩
  have hl : UpperReady 5 (cells5 17) T  :=
    ⟨hhi.trans_lt q5_right_upperV,hhi.trans_lt q5_right_upperS⟩
  obtain ⟨i,hi,hc⟩  := cover (fun i => cells5 (i+14)) 3 hf hl
    (fun i hi => q5_links (by omega) (by omega))
  exact ⟨i+14,by omega,by omega,hc⟩

end ArithmeticTopology.LowQChainCover
#print axioms ArithmeticTopology.LowQChainCover.q5_left
#print axioms ArithmeticTopology.LowQChainCover.q5_right
