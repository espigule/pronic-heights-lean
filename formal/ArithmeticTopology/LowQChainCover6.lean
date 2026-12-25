import ArithmeticTopology.LowQGuards6
import ArithmeticTopology.LowQEndpointGuards
import ArithmeticTopology.StrictCellChains

noncomputable section
namespace ArithmeticTopology.LowQChainCover
open PronicFixedCells LowQGuardCells LowQGuards LowQEndpointGuards StrictCellChains
set_option maxHeartbeats 0

def cells6  :  ℕ  →  Cell
  | 0  =>  q6c0
  | 1  =>  q6c1
  | 2  =>  q6c2
  | 3  =>  q6c3
  | 4  =>  q6c4
  | 5  =>  q6c5
  | 6  =>  q6c6
  | 7  =>  q6c7
  | 8  =>  q6c8
  | 9  =>  q6c9
  | 10  =>  q6c10
  | 11  =>  q6c11
  | 12  =>  q6c12
  | 13  =>  q6c13
  | 14  =>  q6c14
  | 15  =>  q6c15
  | 16  =>  q6c16
  | 17  =>  q6c17
  | 18  =>  q6c18
  | 19  =>  q6c19
  | _  =>  q6c20

private theorem q6_links {i : ℕ} (hi0 : 1 ≤ i) (hi1 : i < 19)  : 
    Linked 6 (cells6 i) (cells6 (i+1))  := by
  interval_cases i
  · exact ⟨q6_link1_lowerV_upperV,q6_link1_lowerV_upperS,q6_link1_lowerS_upperV,q6_link1_lowerS_upperS⟩
  · exact ⟨q6_link2_lowerV_upperV,q6_link2_lowerV_upperS,q6_link2_lowerS_upperV,q6_link2_lowerS_upperS⟩
  · exact ⟨q6_link3_lowerV_upperV,q6_link3_lowerV_upperS,q6_link3_lowerS_upperV,q6_link3_lowerS_upperS⟩
  · exact ⟨q6_link4_lowerV_upperV,q6_link4_lowerV_upperS,q6_link4_lowerS_upperV,q6_link4_lowerS_upperS⟩
  · exact ⟨q6_link5_lowerV_upperV,q6_link5_lowerV_upperS,q6_link5_lowerS_upperV,q6_link5_lowerS_upperS⟩
  · exact ⟨q6_link6_lowerV_upperV,q6_link6_lowerV_upperS,q6_link6_lowerS_upperV,q6_link6_lowerS_upperS⟩
  · exact ⟨q6_link7_lowerV_upperV,q6_link7_lowerV_upperS,q6_link7_lowerS_upperV,q6_link7_lowerS_upperS⟩
  · exact ⟨q6_link8_lowerV_upperV,q6_link8_lowerV_upperS,q6_link8_lowerS_upperV,q6_link8_lowerS_upperS⟩
  · exact ⟨q6_link9_lowerV_upperV,q6_link9_lowerV_upperS,q6_link9_lowerS_upperV,q6_link9_lowerS_upperS⟩
  · exact ⟨q6_link10_lowerV_upperV,q6_link10_lowerV_upperS,q6_link10_lowerS_upperV,q6_link10_lowerS_upperS⟩
  · exact ⟨q6_link11_lowerV_upperV,q6_link11_lowerV_upperS,q6_link11_lowerS_upperV,q6_link11_lowerS_upperS⟩
  · exact ⟨q6_link12_lowerV_upperV,q6_link12_lowerV_upperS,q6_link12_lowerS_upperV,q6_link12_lowerS_upperS⟩
  · exact ⟨q6_link13_lowerV_upperV,q6_link13_lowerV_upperS,q6_link13_lowerS_upperV,q6_link13_lowerS_upperS⟩
  · exact ⟨q6_link14_lowerV_upperV,q6_link14_lowerV_upperS,q6_link14_lowerS_upperV,q6_link14_lowerS_upperS⟩
  · exact ⟨q6_link15_lowerV_upperV,q6_link15_lowerV_upperS,q6_link15_lowerS_upperV,q6_link15_lowerS_upperS⟩
  · exact ⟨q6_link16_lowerV_upperV,q6_link16_lowerV_upperS,q6_link16_lowerS_upperV,q6_link16_lowerS_upperS⟩
  · exact ⟨q6_link17_lowerV_upperV,q6_link17_lowerV_upperS,q6_link17_lowerS_upperV,q6_link17_lowerS_upperS⟩
  · exact ⟨q6_link18_lowerV_upperV,q6_link18_lowerV_upperS,q6_link18_lowerS_upperV,q6_link18_lowerS_upperS⟩

/-- The left finite chain covers up to the central origin, with the return-domain restriction. -/
theorem q6_left {T : ℝ} (hlo : -(6 : ℝ)^3*PronicLowOuterThresholds.Wlo 6 ≤ T) (hhi : T ≤ 0)  : 
     ∃ i : ℕ,1 ≤ i  ∧  i ≤ 16  ∧  Inside 6 (cells6 i) T  ∧  (i ≤ 4  ∨  -2/3 < T)  := by
  have hf : LowerReady 6 (cells6 1) T  :=
    ⟨q6_left_lowerV.trans_le hlo,q6_left_lowerS.trans_le hlo⟩
  by_cases hT : T ≤ -2/3
  · have hl : UpperReady 6 (cells6 4) T  :=
      ⟨hT.trans_lt q6_return_domain_upperV,hT.trans_lt q6_return_domain_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells6 (i+1)) 3 hf hl
      (fun i hi => q6_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inl (by omega)⟩
  · have hl : UpperReady 6 (cells6 16) T  :=
      ⟨hhi.trans_lt q6_middle_upperV,hhi.trans_lt q6_middle_upperS⟩
    obtain ⟨i,hi,hc⟩  := cover (fun i => cells6 (i+1)) 15 hf hl
      (fun i hi => q6_links (by omega) (by omega))
    exact ⟨i+1,by omega,by omega,hc,Or.inr (lt_of_not_ge hT)⟩

/-- The right finite chain reaches the variable-layer threshold. -/
theorem q6_right {T : ℝ} (hlo : 0 ≤ T) (hhi : T ≤ (6 : ℝ)^3*PronicLowOuterThresholds.Ulo 6)  : 
     ∃ i : ℕ,16 ≤ i  ∧  i ≤ 19  ∧  Inside 6 (cells6 i) T  := by
  have hf : LowerReady 6 (cells6 16) T  :=
    ⟨q6_middle_lowerV.trans_le hlo,q6_middle_lowerS.trans_le hlo⟩
  have hl : UpperReady 6 (cells6 19) T  :=
    ⟨hhi.trans_lt q6_right_upperV,hhi.trans_lt q6_right_upperS⟩
  obtain ⟨i,hi,hc⟩  := cover (fun i => cells6 (i+16)) 3 hf hl
    (fun i hi => q6_links (by omega) (by omega))
  exact ⟨i+16,by omega,by omega,hc⟩

end ArithmeticTopology.LowQChainCover
#print axioms ArithmeticTopology.LowQChainCover.q6_left
#print axioms ArithmeticTopology.LowQChainCover.q6_right
