import ArithmeticTopology.BoundedRightGeometry
import ArithmeticTopology.BoundedSeparatorWitnesses
import ArithmeticTopology.BoundedSeparatorB01
import ArithmeticTopology.BoundedSeparatorB02
import ArithmeticTopology.BoundedSeparatorB03
import ArithmeticTopology.BoundedSeparatorB04
import ArithmeticTopology.BoundedSeparatorB05
import ArithmeticTopology.BoundedSeparatorB06
import ArithmeticTopology.BoundedSeparatorB07
import ArithmeticTopology.BoundedSeparatorB08
import ArithmeticTopology.BoundedSeparatorB09
import ArithmeticTopology.BoundedSeparatorB10
import ArithmeticTopology.BoundedSeparatorB11
import ArithmeticTopology.BoundedSeparatorB12
import ArithmeticTopology.BoundedSeparatorB13
import ArithmeticTopology.BoundedSeparatorB14
import ArithmeticTopology.BoundedSeparatorB15
import ArithmeticTopology.BoundedSeparatorB16
import ArithmeticTopology.BoundedSeparatorB17
import ArithmeticTopology.BoundedSeparatorB18
import ArithmeticTopology.BoundedSeparatorB19
import ArithmeticTopology.BoundedSeparatorB20

noncomputable section
namespace ArithmeticTopology.FiniteBoundedRightSeparators
open GraphSeparatorGeometry BoundedEscapeChecker GraphRightGeometry

/-- All heights covered by bounded data record B01, with actual witnesses. -/
theorem b01_separator {h : ℤ} (hl : 23≤h) (hu : h≤23) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (1364663/250000)+(13/200)*T
  let R : ℝ→ℝ := fun T => (119/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b01_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 23 := by
      apply BoundedSeparatorB01.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB01.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB01.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 23 := by
      apply BoundedSeparatorB01.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB01.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB01.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 23 := by
      apply BoundedSeparatorB01.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB01.arc2,L,R]
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB01.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B02, with actual witnesses. -/
theorem b02_separator {h : ℤ} (hl : 24≤h) (hu : h≤25) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (220697/40000)+(4/25)*T
  let R : ℝ→ℝ := fun T => (44437/8000)+(1/10)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b02_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 25 := by
      apply BoundedSeparatorB02.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB02.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB02.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 25 := by
      apply BoundedSeparatorB02.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB02.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB02.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 25 := by
      apply BoundedSeparatorB02.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB02.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB02.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B03, with actual witnesses. -/
theorem b03_separator {h : ℤ} (hl : 34≤h) (hu : h≤35) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (645999/100000)+(17/200)*T
  let R : ℝ→ℝ := fun T => (139/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b03_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 35 := by
      apply BoundedSeparatorB03.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB03.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB03.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 35 := by
      apply BoundedSeparatorB03.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB03.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB03.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 35 := by
      apply BoundedSeparatorB03.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB03.arc2,L,R]
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB03.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B04, with actual witnesses. -/
theorem b04_separator {h : ℤ} (hl : 36≤h) (hu : h≤36) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (150199/23040)+(5/36)*T
  let R : ℝ→ℝ := fun T => (30155/4608)+(1/12)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 1/4) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b04_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 36 := by
      apply BoundedSeparatorB04.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB04.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB04.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 36 := by
      apply BoundedSeparatorB04.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB04.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB04.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 36 := by
      apply BoundedSeparatorB04.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB04.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB04.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B05, with actual witnesses. -/
theorem b05_separator {h : ℤ} (hl : 47≤h) (hu : h≤49) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (7455663/1000000)+(3/25)*T
  let R : ℝ→ℝ := fun T => (159/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b05_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 49 := by
      apply BoundedSeparatorB05.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB05.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB05.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 49 := by
      apply BoundedSeparatorB05.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB05.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB05.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 49 := by
      apply BoundedSeparatorB05.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB05.arc2,L,R]
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB05.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B06, with actual witnesses. -/
theorem b06_separator {h : ℤ} (hl : 62≤h) (hu : h≤64) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (34858037/4096000)+(7/64)*T
  let R : ℝ→ℝ := fun T => (279529/32768)+(1/16)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/16) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b06_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 64 := by
      apply BoundedSeparatorB06.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB06.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB06.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 64 := by
      apply BoundedSeparatorB06.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB06.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB06.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 64 := by
      apply BoundedSeparatorB06.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB06.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB06.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B07, with actual witnesses. -/
theorem b07_separator {h : ℤ} (hl : 79≤h) (hu : h≤81) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (55470581/5832000)+(8/81)*T
  let R : ℝ→ℝ := fun T => (148151/15552)+(1/18)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 1/6) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b07_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 81 := by
      apply BoundedSeparatorB07.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB07.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB07.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 81 := by
      apply BoundedSeparatorB07.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB07.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB07.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 81 := by
      apply BoundedSeparatorB07.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB07.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB07.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B08, with actual witnesses. -/
theorem b08_separator {h : ℤ} (hl : 98≤h) (hu : h≤98) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (654701/62500)+(1/25)*T
  let R : ℝ→ℝ := fun T => (219/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b08_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 98 := by
      apply BoundedSeparatorB08.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB08.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB08.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 98 := by
      apply BoundedSeparatorB08.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB08.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB08.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 98 := by
      apply BoundedSeparatorB08.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB08.arc2,L,R]
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB08.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B09, with actual witnesses. -/
theorem b09_separator {h : ℤ} (hl : 99≤h) (hu : h≤100) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (3363829/320000)+(9/100)*T
  let R : ℝ→ℝ := fun T => (673457/64000)+(1/20)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b09_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 100 := by
      apply BoundedSeparatorB09.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB09.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB09.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 100 := by
      apply BoundedSeparatorB09.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB09.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB09.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 100 := by
      apply BoundedSeparatorB09.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB09.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB09.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B10, with actual witnesses. -/
theorem b10_separator {h : ℤ} (hl : 119≤h) (hu : h≤121) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (191503619/16637500)+(89/968)*T
  let R : ℝ→ℝ := fun T => (3064150091/266200000)+(89/968)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 16/6875) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b10_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 121 := by
      apply BoundedSeparatorB10.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB10.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB10.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 121 := by
      apply BoundedSeparatorB10.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB10.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB10.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 121 := by
      apply BoundedSeparatorB10.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB10.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB10.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B11, with actual witnesses. -/
theorem b11_separator {h : ℤ} (hl : 142≤h) (hu : h≤144) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (34581833/2764800)+(11/144)*T
  let R : ℝ→ℝ := fun T => (461459/36864)+(1/24)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 1/8) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b11_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 144 := by
      apply BoundedSeparatorB11.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB11.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB11.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 144 := by
      apply BoundedSeparatorB11.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB11.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB11.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 144 := by
      apply BoundedSeparatorB11.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB11.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB11.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B12, with actual witnesses. -/
theorem b12_separator {h : ℤ} (hl : 167≤h) (hu : h≤169) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (18263353/1352000)+(12/169)*T
  let R : ℝ→ℝ := fun T => (1900469/140608)+(1/26)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/26) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b12_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 169 := by
      apply BoundedSeparatorB12.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB12.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB12.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 169 := by
      apply BoundedSeparatorB12.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB12.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB12.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 169 := by
      apply BoundedSeparatorB12.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB12.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB12.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B13, with actual witnesses. -/
theorem b13_separator {h : ℤ} (hl : 194≤h) (hu : h≤196) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (7961814209/548800000)+(41/392)*T
  let R : ℝ→ℝ := fun T => (7961913053/548800000)+(41/392)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3513/1400000) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b13_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 196 := by
      apply BoundedSeparatorB13.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB13.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB13.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 196 := by
      apply BoundedSeparatorB13.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB13.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB13.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 196 := by
      apply BoundedSeparatorB13.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB13.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB13.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B14, with actual witnesses. -/
theorem b14_separator {h : ℤ} (hl : 223≤h) (hu : h≤225) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => min ((669853/43200)+(59/600)*T) ((1116439/72000)+(14/225)*T)
  let R : ℝ→ℝ := fun T => (1116959/72000)+(1/30)*T
  have hL : Continuous L := by
    dsimp [L]
    exact (continuous_const.add (continuous_const.mul continuous_id)).min
      (continuous_const.add (continuous_const.mul continuous_id))
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 1/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b14_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    by_cases hcut : t≤1/15
    · have hmin : L (t*(1/10))=(669853/43200)+(59/600)*(t*(1/10)) := by
        dsimp [L]
        rw [min_eq_left (by linarith)]
      rw [hmin] at hx
      have hex : c∉coreClosure 225 := by
        apply BoundedSeparatorB14.arc0_excluded (t := 15*t) (by linarith [ht.1]) (by linarith)
        · rw [hx]
          norm_num [arcX,BoundedSeparatorB14.arc0,L,R]
          ring
        · rw [hT]
          norm_num [arcT,BoundedSeparatorB14.arc0]
          ring
      exact hex (coreClosure_mono hu hc)
    · have hmin : L (t*(1/10))=(1116439/72000)+(14/225)*(t*(1/10)) := by
        dsimp [L]
        rw [min_eq_right (by linarith)]
      rw [hmin] at hx
      have hex : c∉coreClosure 225 := by
        apply BoundedSeparatorB14.arc1_excluded (t := (15*t-1)/14) (by linarith) (by linarith [ht.2])
        · rw [hx]
          norm_num [arcX,BoundedSeparatorB14.arc1,L,R]
          ring
        · rw [hT]
          norm_num [arcT,BoundedSeparatorB14.arc1]
          ring
      exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 225 := by
      apply BoundedSeparatorB14.arc2_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB14.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB14.arc2]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 225 := by
      apply BoundedSeparatorB14.arc3_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB14.arc3,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB14.arc3]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    apply lt_min <;> nlinarith [hT.1]

/-- All heights covered by bounded data record B15, with actual witnesses. -/
theorem b15_separator {h : ℤ} (hl : 254≤h) (hu : h≤256) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (540880149/32768000)+(15/256)*T
  let R : ℝ→ℝ := fun T => (4328585/262144)+(1/32)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/32) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b15_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 256 := by
      apply BoundedSeparatorB15.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB15.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB15.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 256 := by
      apply BoundedSeparatorB15.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB15.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB15.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 256 := by
      apply BoundedSeparatorB15.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB15.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB15.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B16, with actual witnesses. -/
theorem b16_separator {h : ℤ} (hl : 287≤h) (hu : h≤289) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (137616121/7860800)+(16/289)*T
  let R : ℝ→ℝ := fun T => (5506117/314432)+(1/34)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/34) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b16_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 289 := by
      apply BoundedSeparatorB16.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB16.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB16.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 289 := by
      apply BoundedSeparatorB16.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB16.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB16.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 289 := by
      apply BoundedSeparatorB16.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB16.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB16.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B17, with actual witnesses. -/
theorem b17_separator {h : ℤ} (hl : 322≤h) (hu : h≤324) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (172690793/9331200)+(17/324)*T
  let R : ℝ→ℝ := fun T => (2303003/124416)+(1/36)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 1/12) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b17_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 324 := by
      apply BoundedSeparatorB17.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB17.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB17.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 324 := by
      apply BoundedSeparatorB17.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB17.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB17.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 324 := by
      apply BoundedSeparatorB17.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB17.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB17.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B18, with actual witnesses. -/
theorem b18_separator {h : ℤ} (hl : 359≤h) (hu : h≤361) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (1070281797/54872000)+(18/361)*T
  let R : ℝ→ℝ := fun T => (8564333/438976)+(1/38)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/38) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b18_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 361 := by
      apply BoundedSeparatorB18.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB18.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB18.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 361 := by
      apply BoundedSeparatorB18.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB18.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB18.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 361 := by
      apply BoundedSeparatorB18.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB18.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB18.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B19, with actual witnesses. -/
theorem b19_separator {h : ℤ} (hl : 398≤h) (hu : h≤400) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (1312339157/64000000)+(19/400)*T
  let R : ℝ→ℝ := fun T => (10500697/512000)+(1/40)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 3/40) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b19_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 400 := by
      apply BoundedSeparatorB19.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB19.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB19.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 400 := by
      apply BoundedSeparatorB19.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB19.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB19.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 400 := by
      apply BoundedSeparatorB19.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB19.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB19.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- All heights covered by bounded data record B20, with actual witnesses. -/
theorem b20_separator {h : ℤ} (hl : 439≤h) (hu : h≤441) :
    RightCoreSeparator.HasRightSeparator h := by
  let L : ℝ→ℝ := fun T => (1593297533/74088000)+(20/441)*T
  let R : ℝ→ℝ := fun T => (4249415/197568)+(1/42)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine right_separator_of_graphs hL hR (H := 1/14) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b20_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 441 := by
      apply BoundedSeparatorB20.arc0_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB20.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB20.arc0]
        ring
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 441 := by
      apply BoundedSeparatorB20.arc1_excluded (t := t) ht.1 ht.2
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB20.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB20.arc1]
    exact hex (coreClosure_mono hu hc)
  · intro t ht c hx hT hc
    have hex : c∉coreClosure 441 := by
      apply BoundedSeparatorB20.arc2_excluded (t := 1-t) (by linarith [ht.2]) (by linarith [ht.1])
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB20.arc2,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB20.arc2]
        ring
    exact hex (coreClosure_mono hu hc)
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

/-- The exact20-record inventory covers all51 bounded heights q=5,...,21. -/
theorem bounded_family_five_to_twenty_one (h q : ℤ) (hq : 5≤q) (hQ : q≤21)
    (hl : q^2-2≤h) (hu : h≤q^2) : RightCoreSeparator.HasRightSeparator h := by
  interval_cases q <;> norm_num at hl hu
  all_goals interval_cases h
  · exact b01_separator (by norm_num) (by norm_num)
  · exact b02_separator (by norm_num) (by norm_num)
  · exact b02_separator (by norm_num) (by norm_num)
  · exact b03_separator (by norm_num) (by norm_num)
  · exact b03_separator (by norm_num) (by norm_num)
  · exact b04_separator (by norm_num) (by norm_num)
  · exact b05_separator (by norm_num) (by norm_num)
  · exact b05_separator (by norm_num) (by norm_num)
  · exact b05_separator (by norm_num) (by norm_num)
  · exact b06_separator (by norm_num) (by norm_num)
  · exact b06_separator (by norm_num) (by norm_num)
  · exact b06_separator (by norm_num) (by norm_num)
  · exact b07_separator (by norm_num) (by norm_num)
  · exact b07_separator (by norm_num) (by norm_num)
  · exact b07_separator (by norm_num) (by norm_num)
  · exact b08_separator (by norm_num) (by norm_num)
  · exact b09_separator (by norm_num) (by norm_num)
  · exact b09_separator (by norm_num) (by norm_num)
  · exact b10_separator (by norm_num) (by norm_num)
  · exact b10_separator (by norm_num) (by norm_num)
  · exact b10_separator (by norm_num) (by norm_num)
  · exact b11_separator (by norm_num) (by norm_num)
  · exact b11_separator (by norm_num) (by norm_num)
  · exact b11_separator (by norm_num) (by norm_num)
  · exact b12_separator (by norm_num) (by norm_num)
  · exact b12_separator (by norm_num) (by norm_num)
  · exact b12_separator (by norm_num) (by norm_num)
  · exact b13_separator (by norm_num) (by norm_num)
  · exact b13_separator (by norm_num) (by norm_num)
  · exact b13_separator (by norm_num) (by norm_num)
  · exact b14_separator (by norm_num) (by norm_num)
  · exact b14_separator (by norm_num) (by norm_num)
  · exact b14_separator (by norm_num) (by norm_num)
  · exact b15_separator (by norm_num) (by norm_num)
  · exact b15_separator (by norm_num) (by norm_num)
  · exact b15_separator (by norm_num) (by norm_num)
  · exact b16_separator (by norm_num) (by norm_num)
  · exact b16_separator (by norm_num) (by norm_num)
  · exact b16_separator (by norm_num) (by norm_num)
  · exact b17_separator (by norm_num) (by norm_num)
  · exact b17_separator (by norm_num) (by norm_num)
  · exact b17_separator (by norm_num) (by norm_num)
  · exact b18_separator (by norm_num) (by norm_num)
  · exact b18_separator (by norm_num) (by norm_num)
  · exact b18_separator (by norm_num) (by norm_num)
  · exact b19_separator (by norm_num) (by norm_num)
  · exact b19_separator (by norm_num) (by norm_num)
  · exact b19_separator (by norm_num) (by norm_num)
  · exact b20_separator (by norm_num) (by norm_num)
  · exact b20_separator (by norm_num) (by norm_num)
  · exact b20_separator (by norm_num) (by norm_num)

end ArithmeticTopology.FiniteBoundedRightSeparators

#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b01_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b02_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b03_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b04_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b05_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b06_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b07_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b08_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b09_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b10_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b11_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b12_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b13_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b14_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b15_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b16_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b17_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b18_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b19_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.b20_separator
#print axioms ArithmeticTopology.FiniteBoundedRightSeparators.bounded_family_five_to_twenty_one
