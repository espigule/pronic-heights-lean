import ArithmeticTopology.LowQGuards4
import ArithmeticTopology.LowQEndpointGuards
import ArithmeticTopology.StrictCellChains

noncomputable section
namespace ArithmeticTopology.LowQChainCover
open PronicFixedCells LowQGuardCells LowQGuards LowQEndpointGuards StrictCellChains
set_option maxHeartbeats 0

def cells4  :  ℕ  →  Cell
  | 0  =>  q4c0
  | 1  =>  q4c1
  | 2  =>  q4c2
  | 3  =>  q4c3
  | 4  =>  q4c4
  | 5  =>  q4c5
  | 6  =>  q4c6
  | 7  =>  q4c7
  | 8  =>  q4c8
  | 9  =>  q4c9
  | 10  =>  q4c10
  | 11  =>  q4c11
  | 12  =>  q4c12
  | 13  =>  q4c13
  | 14  =>  q4c14
  | 15  =>  q4c15
  | 16  =>  q4c16
  | 17  =>  q4c17
  | 18  =>  q4c18
  | 19  =>  q4c19
  | _  =>  q4c20

private theorem q4_links {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < 19)  : 
    Linked 4 (cells4 i) (cells4 (i+1))  := by
  interval_cases i
  · exact ⟨q4_link1_lowerV_upperV,q4_link1_lowerV_upperS,q4_link1_lowerS_upperV,q4_link1_lowerS_upperS⟩
  · exact ⟨q4_link2_lowerV_upperV,q4_link2_lowerV_upperS,q4_link2_lowerS_upperV,q4_link2_lowerS_upperS⟩
  · exact ⟨q4_link3_lowerV_upperV,q4_link3_lowerV_upperS,q4_link3_lowerS_upperV,q4_link3_lowerS_upperS⟩
  · exact ⟨q4_link4_lowerV_upperV,q4_link4_lowerV_upperS,q4_link4_lowerS_upperV,q4_link4_lowerS_upperS⟩
  · exact ⟨q4_link5_lowerV_upperV,q4_link5_lowerV_upperS,q4_link5_lowerS_upperV,q4_link5_lowerS_upperS⟩
  · exact ⟨q4_link6_lowerV_upperV,q4_link6_lowerV_upperS,q4_link6_lowerS_upperV,q4_link6_lowerS_upperS⟩
  · exact ⟨q4_link7_lowerV_upperV,q4_link7_lowerV_upperS,q4_link7_lowerS_upperV,q4_link7_lowerS_upperS⟩
  · exact ⟨q4_link8_lowerV_upperV,q4_link8_lowerV_upperS,q4_link8_lowerS_upperV,q4_link8_lowerS_upperS⟩
  · exact ⟨q4_link9_lowerV_upperV,q4_link9_lowerV_upperS,q4_link9_lowerS_upperV,q4_link9_lowerS_upperS⟩
  · exact ⟨q4_link10_lowerV_upperV,q4_link10_lowerV_upperS,q4_link10_lowerS_upperV,q4_link10_lowerS_upperS⟩
  · exact ⟨q4_link11_lowerV_upperV,q4_link11_lowerV_upperS,q4_link11_lowerS_upperV,q4_link11_lowerS_upperS⟩
  · exact ⟨q4_link12_lowerV_upperV,q4_link12_lowerV_upperS,q4_link12_lowerS_upperV,q4_link12_lowerS_upperS⟩
  · exact ⟨q4_link13_lowerV_upperV,q4_link13_lowerV_upperS,q4_link13_lowerS_upperV,q4_link13_lowerS_upperS⟩
  · exact ⟨q4_link14_lowerV_upperV,q4_link14_lowerV_upperS,q4_link14_lowerS_upperV,q4_link14_lowerS_upperS⟩
  · exact ⟨q4_link15_lowerV_upperV,q4_link15_lowerV_upperS,q4_link15_lowerS_upperV,q4_link15_lowerS_upperS⟩
  · exact ⟨q4_link16_lowerV_upperV,q4_link16_lowerV_upperS,q4_link16_lowerS_upperV,q4_link16_lowerS_upperS⟩
  · exact ⟨q4_link17_lowerV_upperV,q4_link17_lowerV_upperS,q4_link17_lowerS_upperV,q4_link17_lowerS_upperS⟩
  · exact ⟨q4_link18_lowerV_upperV,q4_link18_lowerV_upperS,q4_link18_lowerS_upperV,q4_link18_lowerS_upperS⟩

/-- The left finite chain covers up to the central origin, with the return-domain restriction. -/
theorem q4_left {T : ℝ} (hlo : -(4 : ℝ)^3*PronicLowOuterThresholds.Wlo 4 ≤ T) (hhi : T ≤ 0)  : 
     ∃ i : ℕ,1 ≤ i  ∧  i ≤ 16  ∧  Inside 4 (cells4 i) T  ∧  (i ≤ 4  ∨  -2/3 < T)  := by
  have hf : LowerReady 4 (cells4 1) T  :=
    ⟨q4_left_lowerV.trans_le hlo,q4_left_lowerS.trans_le hlo⟩
  by_cases hT : T ≤ -2/3
  · have hl : UpperReady 4 (cells4 4) T  :=
      ⟨hT.trans_lt q4_return_domain_upperV,hT.trans_lt q4_return_domain_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells4 (i+1)) 3 hf hl
      (fun i hi => q4_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inl (by omega)⟩
  · have hl : UpperReady 4 (cells4 16) T  :=
      ⟨hhi.trans_lt q4_middle_upperV,hhi.trans_lt q4_middle_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells4 (i+1)) 15 hf hl
      (fun i hi => q4_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inr (lt_of_not_ge hT)⟩

/-- The right finite chain reaches the variable-layer threshold. -/
theorem q4_right {T : ℝ} (hlo : 0 ≤ T) (hhi : T ≤ (4 : ℝ)^3*PronicLowOuterThresholds.Ulo 4)  : 
     ∃ i : ℕ,16 ≤ i  ∧  i ≤ 19  ∧  Inside 4 (cells4 i) T  := by
  have hf : LowerReady 4 (cells4 16) T  :=
    ⟨q4_middle_lowerV.trans_le hlo,q4_middle_lowerS.trans_le hlo⟩
  have hl : UpperReady 4 (cells4 19) T  :=
    ⟨hhi.trans_lt q4_right_upperV,hhi.trans_lt q4_right_upperS⟩
  obtain ⟨i,hi,hc⟩  := cover (fun i => cells4 (i+16)) 3 hf hl
    (fun i hi => q4_links (by omega) (by omega))
  exact ⟨i+16,by omega,by omega,hc⟩

end ArithmeticTopology.LowQChainCover
#print axioms ArithmeticTopology.LowQChainCover.q4_left
#print axioms ArithmeticTopology.LowQChainCover.q4_right
