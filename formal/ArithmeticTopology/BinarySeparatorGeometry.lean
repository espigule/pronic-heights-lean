import ArithmeticTopology.GraphSeparatorGeometry
import ArithmeticTopology.BinarySeparatorArc0
import ArithmeticTopology.BinarySeparatorArc1
import ArithmeticTopology.BinarySeparatorArc2
import ArithmeticTopology.BinarySeparatorArc3
import ArithmeticTopology.BinarySeparatorArc4
import ArithmeticTopology.BinarySeparatorArc5
import ArithmeticTopology.BinarySeparatorArc6
import ArithmeticTopology.BinarySeparatorArc7
import ArithmeticTopology.BinarySeparatorArc8

noncomputable section
open Set
namespace ArithmeticTopology.BinarySeparatorGeometry
open GraphSeparatorGeometry BoundedEscapeChecker

def leftGraph (T:ℝ) : ℝ := (37389/25000)+(915/136)*T+(-1143/272)*max 0 (T-(17/1200000))+(13185/2584)*max 0 (T-(119/6000000))+(-49425/30704)*max 0 (T-(157/6000000))+(11955/8888)*max 0 (T-(43/1000000))+(-977/176)*max 0 (T-(151/3000000))+(38993/9344)*max 0 (T-(83/1500000))

theorem leftGraph_continuous : Continuous leftGraph := by unfold leftGraph; fun_prop

theorem leftGraph_piece0 {T:ℝ} (_hlo:(0)≤T) (hhi:T≤(17/1200000)) :
    leftGraph T=(37389/25000)+(915/136)*T := by
  unfold leftGraph
  rw [max_eq_left (by linarith : T-(17/1200000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(119/6000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(157/6000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(43/1000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(151/3000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(83/1500000)≤(0:ℝ))]
  ring

theorem leftGraph_piece1 {T:ℝ} (hlo:(17/1200000)≤T) (hhi:T≤(119/6000000)) :
    leftGraph T=(1914393/1280000)+(687/272)*T := by
  unfold leftGraph
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(17/1200000))]
  rw [max_eq_left (by linarith : T-(119/6000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(157/6000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(43/1000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(151/3000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(83/1500000)≤(0:ℝ))]
  ring

theorem leftGraph_piece2 {T:ℝ} (hlo:(119/6000000)≤T) (hhi:T≤(157/6000000)) :
    leftGraph T=(181855029/121600000)+(2319/304)*T := by
  unfold leftGraph
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(17/1200000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(119/6000000))]
  rw [max_eq_left (by linarith : T-(157/6000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(43/1000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(151/3000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(83/1500000)≤(0:ℝ))]
  ring

theorem leftGraph_piece3 {T:ℝ} (hlo:(157/6000000)≤T) (hhi:T≤(43/1000000)) :
    leftGraph T=(241682569/161600000)+(4863/808)*T := by
  unfold leftGraph
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(17/1200000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(119/6000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(157/6000000))]
  rw [max_eq_left (by linarith : T-(43/1000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(151/3000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(83/1500000)≤(0:ℝ))]
  ring

theorem leftGraph_piece4 {T:ℝ} (hlo:(43/1000000)≤T) (hhi:T≤(151/3000000)) :
    leftGraph T=(13160423/8800000)+(81/11)*T := by
  unfold leftGraph
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(17/1200000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(119/6000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(157/6000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(43/1000000))]
  rw [max_eq_left (by linarith : T-(151/3000000)≤(0:ℝ))]
  rw [max_eq_left (by linarith : T-(83/1500000)≤(0:ℝ))]
  ring

theorem leftGraph_piece5 {T:ℝ} (hlo:(151/3000000)≤T) (hhi:T≤(83/1500000)) :
    leftGraph T=(71797537/48000000)+(29/16)*T := by
  unfold leftGraph
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(17/1200000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(119/6000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(157/6000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(43/1000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(151/3000000))]
  rw [max_eq_left (by linarith : T-(83/1500000)≤(0:ℝ))]
  ring

theorem leftGraph_piece6 {T:ℝ} (hlo:(83/1500000)≤T) (_hhi:T≤(1/4000)) :
    leftGraph T=(1397442959/934400000)+(55929/9344)*T := by
  unfold leftGraph
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(17/1200000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(119/6000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(157/6000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(43/1000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(151/3000000))]
  rw [max_eq_right (by linarith : (0:ℝ)≤T-(83/1500000))]
  ring

/-- Every point of the entire binary left graph is excluded from the actual core. -/
theorem left_excluded {T:ℝ} (hT0:0≤T) (hT1:T≤1/4000) {c:ℂ}
    (hx:c.re=leftGraph T) (hT:c.im^2=T) : c∉coreClosure 1 := by
  by_cases h0 : T≤(17/1200000)
  · have hlo : (0)≤T := by linarith
    have hhi : T≤(17/1200000) := by linarith
    rw [leftGraph_piece0 hlo hhi] at hx
    apply BinarySeparatorArc0.arc0_excluded (t:=(T-(0))/(17/1200000))
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(17/1200000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc0.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc0.arc0]; ring
  by_cases h1 : T≤(119/6000000)
  · have hlo : (17/1200000)≤T := by linarith
    have hhi : T≤(119/6000000) := by linarith
    rw [leftGraph_piece1 hlo hhi] at hx
    apply BinarySeparatorArc1.arc0_excluded (t:=(T-(17/1200000))/(17/3000000))
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(17/3000000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc1.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc1.arc0]; ring
  by_cases h2 : T≤(157/6000000)
  · have hlo : (119/6000000)≤T := by linarith
    have hhi : T≤(157/6000000) := by linarith
    rw [leftGraph_piece2 hlo hhi] at hx
    apply BinarySeparatorArc2.arc0_excluded (t:=(T-(119/6000000))/(19/3000000))
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(19/3000000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc2.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc2.arc0]; ring
  by_cases h3 : T≤(43/1000000)
  · have hlo : (157/6000000)≤T := by linarith
    have hhi : T≤(43/1000000) := by linarith
    rw [leftGraph_piece3 hlo hhi] at hx
    apply BinarySeparatorArc3.arc0_excluded (t:=(T-(157/6000000))/(101/6000000))
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(101/6000000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc3.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc3.arc0]; ring
  by_cases h4 : T≤(151/3000000)
  · have hlo : (43/1000000)≤T := by linarith
    have hhi : T≤(151/3000000) := by linarith
    rw [leftGraph_piece4 hlo hhi] at hx
    apply BinarySeparatorArc4.arc0_excluded (t:=(T-(43/1000000))/(11/1500000))
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(11/1500000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc4.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc4.arc0]; ring
  by_cases h5 : T≤(83/1500000)
  · have hlo : (151/3000000)≤T := by linarith
    have hhi : T≤(83/1500000) := by linarith
    rw [leftGraph_piece5 hlo hhi] at hx
    apply BinarySeparatorArc5.arc0_excluded (t:=(T-(151/3000000))/(1/200000))
    · apply div_nonneg; linarith; norm_num
    · apply (div_le_one (by norm_num : (0:ℝ)<(1/200000))).mpr; linarith
    · rw [hx]; norm_num [arcX,BinarySeparatorArc5.arc0]; ring
    · rw [hT]; norm_num [arcT,BinarySeparatorArc5.arc0]; ring
  have hlo : (83/1500000)≤T := by linarith
  have hhi : T≤(1/4000) := by linarith
  rw [leftGraph_piece6 hlo hhi] at hx
  apply BinarySeparatorArc6.arc0_excluded (t:=(T-(83/1500000))/(73/375000))
  · apply div_nonneg; linarith; norm_num
  · apply (div_le_one (by norm_num : (0:ℝ)<(73/375000))).mpr; linarith
  · rw [hx]; norm_num [arcX,BinarySeparatorArc6.arc0]; ring
  · rw [hT]; norm_num [arcT,BinarySeparatorArc6.arc0]; ring

/-- Actual binary separation from a point in the certified root disk's graph piece. -/
theorem separator_of_witness {c:ℂ} (hc:c∈coreClosure 1)
    (hlo:(119/6000000:ℝ)≤c.im^2) (hhi:c.im^2≤157/6000000)
    (hx:181855029/121600000+(2319/304)*c.im^2<c.re) (hr:c.re<749/500) :
    Classification.HasCoreSeparator 1 := by
  refine separator_of_graphs leftGraph_continuous (continuous_const : Continuous (fun _:ℝ => (749/500:ℝ)))
    (H:=1/4000) (by norm_num) (by norm_num [leftGraph]) ?_ ?_ ?_ hc ?_
    (y:=1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_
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

end ArithmeticTopology.BinarySeparatorGeometry
