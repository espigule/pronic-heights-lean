import ArithmeticTopology.HeightTwoExclusionCell000
import ArithmeticTopology.HeightTwoExclusionCell001
import ArithmeticTopology.HeightTwoExclusionCell002
import ArithmeticTopology.HeightTwoExclusionCell003
import ArithmeticTopology.HeightTwoExclusionCell004
import ArithmeticTopology.HeightTwoExclusionCell005
import ArithmeticTopology.HeightTwoExclusionCell006
import ArithmeticTopology.HeightTwoExclusionCell007
import ArithmeticTopology.HeightTwoExclusionCell008
import ArithmeticTopology.HeightTwoExclusionCell009
import ArithmeticTopology.HeightTwoExclusionCell010
import ArithmeticTopology.HeightTwoExclusionCell011
import ArithmeticTopology.HeightTwoExclusionCell012
import ArithmeticTopology.HeightTwoExclusionCell013
import ArithmeticTopology.HeightTwoExclusionCell014
import ArithmeticTopology.HeightTwoExclusionCell015
import ArithmeticTopology.HeightTwoExclusionCell016
import ArithmeticTopology.HeightTwoExclusionCell017
import ArithmeticTopology.HeightTwoExclusionCell018
import ArithmeticTopology.HeightTwoExclusionCell019
import ArithmeticTopology.HeightTwoExclusionCell020
import ArithmeticTopology.RootSymmetry
import ArithmeticTopology.HeightTwoGapTrace

noncomputable section
namespace ArithmeticTopology.HeightTwoCompactExclusion
open BoundedEscapeChecker
set_option maxHeartbeats 0
def arc : Arc := ⟨2500/1359,39/20,0,0⟩
def cells : List DeepEscapeChecker.Cell := [HeightTwoExclusionCell000.cell,HeightTwoExclusionCell001.cell,HeightTwoExclusionCell002.cell,HeightTwoExclusionCell003.cell,HeightTwoExclusionCell004.cell,HeightTwoExclusionCell005.cell,HeightTwoExclusionCell006.cell,HeightTwoExclusionCell007.cell,HeightTwoExclusionCell008.cell,HeightTwoExclusionCell009.cell,HeightTwoExclusionCell010.cell,HeightTwoExclusionCell011.cell,HeightTwoExclusionCell012.cell,HeightTwoExclusionCell013.cell,HeightTwoExclusionCell014.cell,HeightTwoExclusionCell015.cell,HeightTwoExclusionCell016.cell,HeightTwoExclusionCell017.cell,HeightTwoExclusionCell018.cell,HeightTwoExclusionCell019.cell,HeightTwoExclusionCell020.cell]
theorem cells_checked : cells.all (DeepEscapeChecker.cellCheck 2 arc)=true := by
  have h0 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell000.cell=true := HeightTwoExclusionCell000.checked
  have h1 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell001.cell=true := HeightTwoExclusionCell001.checked
  have h2 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell002.cell=true := HeightTwoExclusionCell002.checked
  have h3 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell003.cell=true := HeightTwoExclusionCell003.checked
  have h4 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell004.cell=true := HeightTwoExclusionCell004.checked
  have h5 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell005.cell=true := HeightTwoExclusionCell005.checked
  have h6 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell006.cell=true := HeightTwoExclusionCell006.checked
  have h7 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell007.cell=true := HeightTwoExclusionCell007.checked
  have h8 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell008.cell=true := HeightTwoExclusionCell008.checked
  have h9 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell009.cell=true := HeightTwoExclusionCell009.checked
  have h10 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell010.cell=true := HeightTwoExclusionCell010.checked
  have h11 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell011.cell=true := HeightTwoExclusionCell011.checked
  have h12 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell012.cell=true := HeightTwoExclusionCell012.checked
  have h13 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell013.cell=true := HeightTwoExclusionCell013.checked
  have h14 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell014.cell=true := HeightTwoExclusionCell014.checked
  have h15 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell015.cell=true := HeightTwoExclusionCell015.checked
  have h16 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell016.cell=true := HeightTwoExclusionCell016.checked
  have h17 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell017.cell=true := HeightTwoExclusionCell017.checked
  have h18 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell018.cell=true := HeightTwoExclusionCell018.checked
  have h19 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell019.cell=true := HeightTwoExclusionCell019.checked
  have h20 : DeepEscapeChecker.cellCheck 2 arc HeightTwoExclusionCell020.cell=true := HeightTwoExclusionCell020.checked
  simp only [cells,List.all_cons,List.all_nil,Bool.and_self,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20]
theorem chain_checked : BernsteinCertificate.intervalChainCheck 0 1
    (cells.map (fun c=>(c.left,c.right)))=true := by decide +kernel
theorem real_not_mem_core {x:ℝ} (hl:(2500:ℝ)/1359≤x) (hr:x≤39/20) :
    (x:ℂ)∉coreClosure 2 := by
  let t := (x-2500/1359)/(39/20-2500/1359)
  have ht0 : 0≤t := by dsimp [t]; exact div_nonneg (sub_nonneg.mpr hl) (by norm_num)
  have ht1 : t≤1 := by dsimp [t]; apply (div_le_one (by norm_num : (0:ℝ)<39/20-2500/1359)).mpr; linarith
  apply DeepEscapeChecker.checked_arc_not_mem_core (by norm_num : 1≤(2:ℕ)) arc cells chain_checked cells_checked ht0 ht1
  · simp only [Complex.ofReal_re,arcX,arc]
    dsimp [t]
    field_simp
    ring
  · simp [arcT,arc]
theorem signed_real_not_mem_core {x:ℝ} (hl:(2500:ℝ)/1359≤|x|) (hr:|x|≤39/20) :
    (x:ℂ)∉coreClosure 2 := by
  intro hc
  by_cases hx:0≤x
  · rw [abs_of_nonneg hx] at hl hr
    exact real_not_mem_core hl hr hc
  · have hx':x<0 := lt_of_not_ge hx
    rw [abs_of_neg hx'] at hl hr
    exact real_not_mem_core hl hr (by simpa using RootSymmetry.core_neg_mem hc)
theorem real_core_small_or_endpoint {x:ℝ} (hc:(x:ℂ)∈coreClosure 2) :
    |x|<2500/1359 ∨ |x|=2 := by
  rcases HeightTwoGapTrace.real_core_small_or_endpoint hc with hs|he
  · left
    by_contra hn
    exact signed_real_not_mem_core (le_of_not_gt hn) hs.le hc
  · exact Or.inr he
end ArithmeticTopology.HeightTwoCompactExclusion
#print axioms ArithmeticTopology.HeightTwoCompactExclusion.cells_checked
#print axioms ArithmeticTopology.HeightTwoCompactExclusion.chain_checked
#print axioms ArithmeticTopology.HeightTwoCompactExclusion.real_not_mem_core
#print axioms ArithmeticTopology.HeightTwoCompactExclusion.signed_real_not_mem_core
#print axioms ArithmeticTopology.HeightTwoCompactExclusion.real_core_small_or_endpoint
