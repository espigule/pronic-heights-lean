import ArithmeticTopology.GraphRightGeometry
import ArithmeticTopology.SmallSeparatorBarrier4
import ArithmeticTopology.SmallSeparatorBarrier5
import ArithmeticTopology.SmallSeparatorBarrier6
import ArithmeticTopology.SmallSeparatorBarrier9
import ArithmeticTopology.SmallSeparatorBarrier10

noncomputable section
namespace ArithmeticTopology.SmallDiskRightGeometry
open GraphSeparatorGeometry BoundedEscapeChecker

theorem height3_separator_of_witness {c:ℂ} (hc:c∈coreClosure 3)
    (hT:c.im^2<(1/20)) (hx:(2209/1000)+(9/10)*c.im^2<c.re) (hr:c.re<(23/10)) :
    RightCoreSeparator.HasRightSeparator 3 := by
  let L : ℝ→ℝ := fun T => (2209/1000)+(9/10)*T
  let R : ℝ→ℝ := fun _ => (23/10)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H:=1/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier4.arc0_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier4.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier4.arc0]
      ring
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier4.arc1_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier4.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier4.arc1]
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier4.arc2_excluded (t:=1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier4.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier4.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem height4_separator_of_witness {c:ℂ} (hc:c∈coreClosure 4)
    (hT:c.im^2<(2/25)) (hx:(2551/1000)+(33/50)*c.im^2<c.re) (hr:c.re<(131/50)) :
    RightCoreSeparator.HasRightSeparator 4 := by
  let L : ℝ→ℝ := fun T => (2551/1000)+(33/50)*T
  let R : ℝ→ℝ := fun _ => (131/50)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H:=2/25) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier5.arc0_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier5.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier5.arc0]
      ring
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier5.arc1_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier5.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier5.arc1]
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier5.arc2_excluded (t:=1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier5.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier5.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem height5_separator_of_witness {c:ℂ} (hc:c∈coreClosure 5)
    (hT:c.im^2<(1/2)) (hx:(71/25)+(9/20)*c.im^2<c.re) (hr:c.re<(16/5)) :
    RightCoreSeparator.HasRightSeparator 5 := by
  let L : ℝ→ℝ := fun T => (71/25)+(9/20)*T
  let R : ℝ→ℝ := fun _ => (16/5)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H:=1/2) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier6.arc0_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier6.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier6.arc0]
      ring
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier6.arc1_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier6.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier6.arc1]
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier6.arc2_excluded (t:=1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier6.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier6.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem height8_separator_of_witness {c:ℂ} (hc:c∈coreClosure 8)
    (hT:c.im^2<(2/5)) (hx:(683/200)+(2/5)*c.im^2<c.re) (hr:c.re<(18/5)) :
    RightCoreSeparator.HasRightSeparator 8 := by
  let L : ℝ→ℝ := fun T => (683/200)+(2/5)*T
  let R : ℝ→ℝ := fun _ => (18/5)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H:=2/5) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier9.arc0_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier9.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier9.arc0]
      ring
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier9.arc1_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier9.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier9.arc1]
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier9.arc2_excluded (t:=1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier9.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier9.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem height9_separator_of_witness {c:ℂ} (hc:c∈coreClosure 9)
    (hT:c.im^2<(3/100)) (hx:(7057/2000)+(14/25)*c.im^2<c.re) (hr:c.re<(73/20)) :
    RightCoreSeparator.HasRightSeparator 9 := by
  let L : ℝ→ℝ := fun T => (7057/2000)+(14/25)*T
  let R : ℝ→ℝ := fun _ => (73/20)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine GraphRightGeometry.right_separator_of_graphs hL hR (H:=3/100) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier10.arc0_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier10.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier10.arc0]
      ring
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier10.arc1_excluded (t:=t) ht.1 ht.2
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier10.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier10.arc1]
  · intro t ht z hz hTz
    apply SmallSeparatorBarrier10.arc2_excluded (t:=1-t) (by linarith [ht.2]) (by linarith [ht.1])
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier10.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier10.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

end ArithmeticTopology.SmallDiskRightGeometry

#print axioms ArithmeticTopology.SmallDiskRightGeometry.height3_separator_of_witness
#print axioms ArithmeticTopology.SmallDiskRightGeometry.height4_separator_of_witness
#print axioms ArithmeticTopology.SmallDiskRightGeometry.height5_separator_of_witness
#print axioms ArithmeticTopology.SmallDiskRightGeometry.height8_separator_of_witness
#print axioms ArithmeticTopology.SmallDiskRightGeometry.height9_separator_of_witness
