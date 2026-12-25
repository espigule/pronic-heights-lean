import ArithmeticTopology.GraphRightGeometry
import ArithmeticTopology.BinarySeparatorGeometry
import ArithmeticTopology.PolynomialWitness2
noncomputable section
open Set
namespace ArithmeticTopology.BinaryRightSeparator
open GraphSeparatorGeometry BinarySeparatorGeometry BoundedEscapeChecker

theorem leftGraph_gt_one {T : ℝ} (hl : 0 ≤ T) (hu : T ≤ 1/4000) :
    1 < leftGraph T := by
  by_cases h0 : T ≤ 17/1200000
  · rw [leftGraph_piece0 hl h0]
    linarith
  by_cases h1 : T ≤ 119/6000000
  · rw [leftGraph_piece1 (by linarith) h1]
    linarith
  by_cases h2 : T ≤ 157/6000000
  · rw [leftGraph_piece2 (by linarith) h2]
    linarith
  by_cases h3 : T ≤ 43/1000000
  · rw [leftGraph_piece3 (by linarith) h3]
    linarith
  by_cases h4 : T ≤ 151/3000000
  · rw [leftGraph_piece4 (by linarith) h4]
    linarith
  by_cases h5 : T ≤ 83/1500000
  · rw [leftGraph_piece5 (by linarith) h5]
    linarith
  rw [leftGraph_piece6 (by linarith) hu]
  linarith

theorem separator_of_witness {c:ℂ} (hc:c∈coreClosure 1)
    (hlo:(119/6000000:ℝ)≤c.im^2) (hhi:c.im^2≤157/6000000)
    (hx:181855029/121600000+(2319/304)*c.im^2<c.re) (hr:c.re<749/500) :
    RightCoreSeparator.HasRightSeparator 1 := by
  refine GraphRightGeometry.right_separator_of_graphs leftGraph_continuous (continuous_const : Continuous (fun _:ℝ => (749/500:ℝ)))
    (H:=1/4000) (by norm_num) (by norm_num [leftGraph]) ?_ ?_ ?_ hc ?_
    (y:=1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hT
    exact left_excluded (by nlinarith [ht.1]) (by nlinarith [ht.2]) hz hT
  · intro t ht z hz hT
    apply BinarySeparatorArc7.arc0_excluded ht.1 ht.2
    · rw [hz]; norm_num [leftGraph,arcX,BinarySeparatorArc7.arc0]; ring
    · simpa [arcT,BinarySeparatorArc7.arc0] using hT
  · intro t ht z hz hT
    apply BinarySeparatorArc8.arc0_excluded (t:=1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · simpa [arcX,BinarySeparatorArc8.arc0] using hz
    · rw [hT]; norm_num [arcT,BinarySeparatorArc8.arc0]; ring
  · change c.im^2<1/4000 ∧ leftGraph (c.im^2)<c.re ∧ c.re<749/500
    exact ⟨by linarith,by rw [leftGraph_piece2 hlo hhi]; exact hx,hr⟩
  · norm_num [region,leftGraph]
  · intro t ht
    exact leftGraph_gt_one ht.1 ht.2

theorem height_one : RightCoreSeparator.HasRightSeparator 1 := by
  obtain ⟨c,hc,hlo,hhi,hL,hR⟩ := PolynomialWitness2.exists_core_in_region
  exact separator_of_witness hc hlo hhi hL hR
end ArithmeticTopology.BinaryRightSeparator
#print axioms ArithmeticTopology.BinaryRightSeparator.leftGraph_gt_one
#print axioms ArithmeticTopology.BinaryRightSeparator.separator_of_witness
#print axioms ArithmeticTopology.BinaryRightSeparator.height_one
