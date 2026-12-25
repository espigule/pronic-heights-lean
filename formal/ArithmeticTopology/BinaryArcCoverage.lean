import ArithmeticTopology.FiniteArcInventory
import ArithmeticTopology.BinaryRightSeparator

noncomputable section
open Set
namespace ArithmeticTopology.BinaryArcCoverage
open BoundedEscapeChecker BinarySeparatorGeometry FiniteArcInventory GraphSeparatorGeometry

theorem left_covered {T:ℝ} (hT0:0≤T) (hT1:T≤1/4000) {c:ℂ}
    (hx:c.re=leftGraph T) (hT:c.im^2=T) : ∃ arc∈binaryArcs, ∃ t∈Icc (0:ℝ) 1, c.re=arcX arc t ∧ c.im^2=arcT arc t := by
  by_cases h0 : T≤(17/1200000)
  · have hlo : (0)≤T := by linarith
    have hhi : T≤(17/1200000) := by linarith
    rw [leftGraph_piece0 hlo hhi] at hx
    refine ⟨BinarySeparatorArc0.arc0, by simp [binaryArcs], (T-(0))/(17/1200000), ⟨?_,?_⟩,?_,?_⟩
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(17/1200000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc0.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc0.arc0]; ring
  by_cases h1 : T≤(119/6000000)
  · have hlo : (17/1200000)≤T := by linarith
    have hhi : T≤(119/6000000) := by linarith
    rw [leftGraph_piece1 hlo hhi] at hx
    refine ⟨BinarySeparatorArc1.arc0, by simp [binaryArcs], (T-(17/1200000))/(17/3000000), ⟨?_,?_⟩,?_,?_⟩
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(17/3000000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc1.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc1.arc0]; ring
  by_cases h2 : T≤(157/6000000)
  · have hlo : (119/6000000)≤T := by linarith
    have hhi : T≤(157/6000000) := by linarith
    rw [leftGraph_piece2 hlo hhi] at hx
    refine ⟨BinarySeparatorArc2.arc0, by simp [binaryArcs], (T-(119/6000000))/(19/3000000), ⟨?_,?_⟩,?_,?_⟩
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(19/3000000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc2.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc2.arc0]; ring
  by_cases h3 : T≤(43/1000000)
  · have hlo : (157/6000000)≤T := by linarith
    have hhi : T≤(43/1000000) := by linarith
    rw [leftGraph_piece3 hlo hhi] at hx
    refine ⟨BinarySeparatorArc3.arc0, by simp [binaryArcs], (T-(157/6000000))/(101/6000000), ⟨?_,?_⟩,?_,?_⟩
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(101/6000000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc3.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc3.arc0]; ring
  by_cases h4 : T≤(151/3000000)
  · have hlo : (43/1000000)≤T := by linarith
    have hhi : T≤(151/3000000) := by linarith
    rw [leftGraph_piece4 hlo hhi] at hx
    refine ⟨BinarySeparatorArc4.arc0, by simp [binaryArcs], (T-(43/1000000))/(11/1500000), ⟨?_,?_⟩,?_,?_⟩
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(11/1500000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc4.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc4.arc0]; ring
  by_cases h5 : T≤(83/1500000)
  · have hlo : (151/3000000)≤T := by linarith
    have hhi : T≤(83/1500000) := by linarith
    rw [leftGraph_piece5 hlo hhi] at hx
    refine ⟨BinarySeparatorArc5.arc0, by simp [binaryArcs], (T-(151/3000000))/(1/200000), ⟨?_,?_⟩,?_,?_⟩
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(1/200000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc5.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc5.arc0]; ring
  have hlo : (83/1500000)≤T := by linarith
  have hhi : T≤(1/4000) := by linarith
  rw [leftGraph_piece6 hlo hhi] at hx
  refine ⟨BinarySeparatorArc6.arc0, by simp [binaryArcs], (T-(83/1500000))/(73/375000), ⟨?_,?_⟩,?_,?_⟩
  · apply div_nonneg; linarith; norm_num
  · apply (div_le_one (by norm_num : (0:ℝ)<(73/375000))).mpr; linarith
  · rw [hx]; norm_num [arcX,BinarySeparatorArc6.arc0]; ring
  · rw [hT]; norm_num [arcT,BinarySeparatorArc6.arc0]; ring


def rightRegion : Set ℂ := region leftGraph (fun _=>749/500) (1/4000)

theorem frontier_covered {z:ℂ} (hz:z∈frontier rightRegion) :
    ∃ arc∈binaryArcs, ∃t∈Icc (0:ℝ) 1, z.re=arcX arc t ∧ z.im^2=arcT arc t := by
  obtain ⟨t,ht,hcases⟩ := frontier_three_graphs leftGraph_continuous
    (continuous_const : Continuous (fun _:ℝ => (749/500:ℝ)))
    (by norm_num : (0:ℝ)<1/4000) (by norm_num [leftGraph] : leftGraph (1/4000)<749/500) hz
  rcases hcases with hl|hu|hr
  · exact left_covered (by nlinarith [ht.1]) (by nlinarith [ht.2]) hl.1 hl.2
  · refine ⟨BinarySeparatorArc7.arc0,by simp [binaryArcs],t,ht,?_,?_⟩
    · rw [hu.1]; norm_num [leftGraph,arcX,BinarySeparatorArc7.arc0]; ring
    · simpa [arcT,BinarySeparatorArc7.arc0] using hu.2
  · refine ⟨BinarySeparatorArc8.arc0,by simp [binaryArcs],1-t,
      ⟨by linarith [ht.2],by linarith [ht.1]⟩,?_,?_⟩
    · simpa [arcX,BinarySeparatorArc8.arc0] using hr.1
    · rw [hr.2]; norm_num [arcT,BinarySeparatorArc8.arc0]; ring

end ArithmeticTopology.BinaryArcCoverage
