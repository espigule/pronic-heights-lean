import ArithmeticTopology.CoveredGraphSeparator
import ArithmeticTopology.BoundedSeparatorWitnesses

noncomputable section
namespace ArithmeticTopology.FiniteCoveredSeparators
open GraphSeparatorGeometry BoundedEscapeChecker CoveredGraphSeparator FiniteArcInventory

theorem b01_covered {h : ℤ} (hl : 23≤h) (hu : h≤23) :
    HasCoveredRightSeparator h BoundedSeparatorB01_arcs := by
  let L : ℝ→ℝ := fun T => (1364663/250000)+(13/200)*T
  let R : ℝ→ℝ := fun T => (119/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB01_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b01_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB01.arc0,by simp [BoundedSeparatorB01_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB01.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB01.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB01.arc1,by simp [BoundedSeparatorB01_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB01.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB01.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB01.arc2,by simp [BoundedSeparatorB01_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB01.arc2,L,R]
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB01.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b02_covered {h : ℤ} (hl : 24≤h) (hu : h≤25) :
    HasCoveredRightSeparator h BoundedSeparatorB02_arcs := by
  let L : ℝ→ℝ := fun T => (220697/40000)+(4/25)*T
  let R : ℝ→ℝ := fun T => (44437/8000)+(1/10)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB02_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b02_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB02.arc0,by simp [BoundedSeparatorB02_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB02.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB02.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB02.arc1,by simp [BoundedSeparatorB02_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB02.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB02.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB02.arc2,by simp [BoundedSeparatorB02_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB02.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB02.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b03_covered {h : ℤ} (hl : 34≤h) (hu : h≤35) :
    HasCoveredRightSeparator h BoundedSeparatorB03_arcs := by
  let L : ℝ→ℝ := fun T => (645999/100000)+(17/200)*T
  let R : ℝ→ℝ := fun T => (139/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB03_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b03_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB03.arc0,by simp [BoundedSeparatorB03_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB03.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB03.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB03.arc1,by simp [BoundedSeparatorB03_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB03.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB03.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB03.arc2,by simp [BoundedSeparatorB03_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB03.arc2,L,R]
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB03.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b04_covered {h : ℤ} (hl : 36≤h) (hu : h≤36) :
    HasCoveredRightSeparator h BoundedSeparatorB04_arcs := by
  let L : ℝ→ℝ := fun T => (150199/23040)+(5/36)*T
  let R : ℝ→ℝ := fun T => (30155/4608)+(1/12)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB04_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 1/4) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b04_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB04.arc0,by simp [BoundedSeparatorB04_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB04.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB04.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB04.arc1,by simp [BoundedSeparatorB04_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB04.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB04.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB04.arc2,by simp [BoundedSeparatorB04_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB04.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB04.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b05_covered {h : ℤ} (hl : 47≤h) (hu : h≤49) :
    HasCoveredRightSeparator h BoundedSeparatorB05_arcs := by
  let L : ℝ→ℝ := fun T => (7455663/1000000)+(3/25)*T
  let R : ℝ→ℝ := fun T => (159/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB05_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b05_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB05.arc0,by simp [BoundedSeparatorB05_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB05.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB05.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB05.arc1,by simp [BoundedSeparatorB05_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB05.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB05.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB05.arc2,by simp [BoundedSeparatorB05_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB05.arc2,L,R]
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB05.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b06_covered {h : ℤ} (hl : 62≤h) (hu : h≤64) :
    HasCoveredRightSeparator h BoundedSeparatorB06_arcs := by
  let L : ℝ→ℝ := fun T => (34858037/4096000)+(7/64)*T
  let R : ℝ→ℝ := fun T => (279529/32768)+(1/16)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB06_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/16) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b06_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB06.arc0,by simp [BoundedSeparatorB06_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB06.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB06.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB06.arc1,by simp [BoundedSeparatorB06_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB06.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB06.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB06.arc2,by simp [BoundedSeparatorB06_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB06.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB06.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b07_covered {h : ℤ} (hl : 79≤h) (hu : h≤81) :
    HasCoveredRightSeparator h BoundedSeparatorB07_arcs := by
  let L : ℝ→ℝ := fun T => (55470581/5832000)+(8/81)*T
  let R : ℝ→ℝ := fun T => (148151/15552)+(1/18)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB07_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 1/6) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b07_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB07.arc0,by simp [BoundedSeparatorB07_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB07.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB07.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB07.arc1,by simp [BoundedSeparatorB07_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB07.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB07.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB07.arc2,by simp [BoundedSeparatorB07_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB07.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB07.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b08_covered {h : ℤ} (hl : 98≤h) (hu : h≤98) :
    HasCoveredRightSeparator h BoundedSeparatorB08_arcs := by
  let L : ℝ→ℝ := fun T => (654701/62500)+(1/25)*T
  let R : ℝ→ℝ := fun T => (219/20)+(0)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB08_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 7/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b08_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB08.arc0,by simp [BoundedSeparatorB08_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB08.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB08.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB08.arc1,by simp [BoundedSeparatorB08_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB08.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB08.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB08.arc2,by simp [BoundedSeparatorB08_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB08.arc2,L,R]
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB08.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b09_covered {h : ℤ} (hl : 99≤h) (hu : h≤100) :
    HasCoveredRightSeparator h BoundedSeparatorB09_arcs := by
  let L : ℝ→ℝ := fun T => (3363829/320000)+(9/100)*T
  let R : ℝ→ℝ := fun T => (673457/64000)+(1/20)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB09_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b09_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB09.arc0,by simp [BoundedSeparatorB09_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB09.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB09.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB09.arc1,by simp [BoundedSeparatorB09_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB09.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB09.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB09.arc2,by simp [BoundedSeparatorB09_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB09.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB09.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b10_covered {h : ℤ} (hl : 119≤h) (hu : h≤121) :
    HasCoveredRightSeparator h BoundedSeparatorB10_arcs := by
  let L : ℝ→ℝ := fun T => (191503619/16637500)+(89/968)*T
  let R : ℝ→ℝ := fun T => (3064150091/266200000)+(89/968)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB10_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 16/6875) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b10_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB10.arc0,by simp [BoundedSeparatorB10_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB10.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB10.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB10.arc1,by simp [BoundedSeparatorB10_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB10.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB10.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB10.arc2,by simp [BoundedSeparatorB10_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB10.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB10.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b11_covered {h : ℤ} (hl : 142≤h) (hu : h≤144) :
    HasCoveredRightSeparator h BoundedSeparatorB11_arcs := by
  let L : ℝ→ℝ := fun T => (34581833/2764800)+(11/144)*T
  let R : ℝ→ℝ := fun T => (461459/36864)+(1/24)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB11_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 1/8) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b11_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB11.arc0,by simp [BoundedSeparatorB11_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB11.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB11.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB11.arc1,by simp [BoundedSeparatorB11_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB11.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB11.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB11.arc2,by simp [BoundedSeparatorB11_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB11.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB11.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b12_covered {h : ℤ} (hl : 167≤h) (hu : h≤169) :
    HasCoveredRightSeparator h BoundedSeparatorB12_arcs := by
  let L : ℝ→ℝ := fun T => (18263353/1352000)+(12/169)*T
  let R : ℝ→ℝ := fun T => (1900469/140608)+(1/26)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB12_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/26) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b12_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB12.arc0,by simp [BoundedSeparatorB12_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB12.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB12.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB12.arc1,by simp [BoundedSeparatorB12_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB12.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB12.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB12.arc2,by simp [BoundedSeparatorB12_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB12.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB12.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b13_covered {h : ℤ} (hl : 194≤h) (hu : h≤196) :
    HasCoveredRightSeparator h BoundedSeparatorB13_arcs := by
  let L : ℝ→ℝ := fun T => (7961814209/548800000)+(41/392)*T
  let R : ℝ→ℝ := fun T => (7961913053/548800000)+(41/392)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB13_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3513/1400000) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b13_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB13.arc0,by simp [BoundedSeparatorB13_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB13.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB13.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB13.arc1,by simp [BoundedSeparatorB13_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB13.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB13.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB13.arc2,by simp [BoundedSeparatorB13_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB13.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB13.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b14_covered {h : ℤ} (hl : 223≤h) (hu : h≤225) :
    HasCoveredRightSeparator h BoundedSeparatorB14_arcs := by
  let L : ℝ→ℝ := fun T => min ((669853/43200)+(59/600)*T) ((1116439/72000)+(14/225)*T)
  let R : ℝ→ℝ := fun T => (1116959/72000)+(1/30)*T
  have hL : Continuous L := by
    dsimp [L]
    exact (continuous_const.add (continuous_const.mul continuous_id)).min
      (continuous_const.add (continuous_const.mul continuous_id))
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB14_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 1/10) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b14_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    by_cases hcut : t≤1/15
    · have hmin : L (t*(1/10))=(669853/43200)+(59/600)*(t*(1/10)) := by
        dsimp [L]
        rw [min_eq_left (by linarith)]
      rw [hmin] at hx
      refine ⟨BoundedSeparatorB14.arc0,by simp [BoundedSeparatorB14_arcs],15*t,⟨(by linarith [ht.1]),(by linarith)⟩,?_,?_⟩
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB14.arc0,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB14.arc0]
        ring
    · have hmin : L (t*(1/10))=(1116439/72000)+(14/225)*(t*(1/10)) := by
        dsimp [L]
        rw [min_eq_right (by linarith)]
      rw [hmin] at hx
      refine ⟨BoundedSeparatorB14.arc1,by simp [BoundedSeparatorB14_arcs],(15*t-1)/14,⟨(by linarith),(by linarith [ht.2])⟩,?_,?_⟩
      · rw [hx]
        norm_num [arcX,BoundedSeparatorB14.arc1,L,R]
        ring
      · rw [hT]
        norm_num [arcT,BoundedSeparatorB14.arc1]
        ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB14.arc2,by simp [BoundedSeparatorB14_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB14.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB14.arc2]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB14.arc3,by simp [BoundedSeparatorB14_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB14.arc3,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB14.arc3]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    apply lt_min <;> nlinarith [hT.1]

theorem b15_covered {h : ℤ} (hl : 254≤h) (hu : h≤256) :
    HasCoveredRightSeparator h BoundedSeparatorB15_arcs := by
  let L : ℝ→ℝ := fun T => (540880149/32768000)+(15/256)*T
  let R : ℝ→ℝ := fun T => (4328585/262144)+(1/32)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB15_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/32) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b15_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB15.arc0,by simp [BoundedSeparatorB15_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB15.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB15.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB15.arc1,by simp [BoundedSeparatorB15_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB15.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB15.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB15.arc2,by simp [BoundedSeparatorB15_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB15.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB15.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b16_covered {h : ℤ} (hl : 287≤h) (hu : h≤289) :
    HasCoveredRightSeparator h BoundedSeparatorB16_arcs := by
  let L : ℝ→ℝ := fun T => (137616121/7860800)+(16/289)*T
  let R : ℝ→ℝ := fun T => (5506117/314432)+(1/34)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB16_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/34) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b16_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB16.arc0,by simp [BoundedSeparatorB16_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB16.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB16.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB16.arc1,by simp [BoundedSeparatorB16_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB16.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB16.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB16.arc2,by simp [BoundedSeparatorB16_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB16.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB16.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b17_covered {h : ℤ} (hl : 322≤h) (hu : h≤324) :
    HasCoveredRightSeparator h BoundedSeparatorB17_arcs := by
  let L : ℝ→ℝ := fun T => (172690793/9331200)+(17/324)*T
  let R : ℝ→ℝ := fun T => (2303003/124416)+(1/36)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB17_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 1/12) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b17_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB17.arc0,by simp [BoundedSeparatorB17_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB17.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB17.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB17.arc1,by simp [BoundedSeparatorB17_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB17.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB17.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB17.arc2,by simp [BoundedSeparatorB17_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB17.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB17.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b18_covered {h : ℤ} (hl : 359≤h) (hu : h≤361) :
    HasCoveredRightSeparator h BoundedSeparatorB18_arcs := by
  let L : ℝ→ℝ := fun T => (1070281797/54872000)+(18/361)*T
  let R : ℝ→ℝ := fun T => (8564333/438976)+(1/38)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB18_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/38) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b18_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB18.arc0,by simp [BoundedSeparatorB18_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB18.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB18.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB18.arc1,by simp [BoundedSeparatorB18_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB18.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB18.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB18.arc2,by simp [BoundedSeparatorB18_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB18.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB18.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b19_covered {h : ℤ} (hl : 398≤h) (hu : h≤400) :
    HasCoveredRightSeparator h BoundedSeparatorB19_arcs := by
  let L : ℝ→ℝ := fun T => (1312339157/64000000)+(19/400)*T
  let R : ℝ→ℝ := fun T => (10500697/512000)+(1/40)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB19_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 3/40) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b19_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB19.arc0,by simp [BoundedSeparatorB19_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB19.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB19.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB19.arc1,by simp [BoundedSeparatorB19_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB19.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB19.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB19.arc2,by simp [BoundedSeparatorB19_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB19.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB19.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

theorem b20_covered {h : ℤ} (hl : 439≤h) (hu : h≤441) :
    HasCoveredRightSeparator h BoundedSeparatorB20_arcs := by
  let L : ℝ→ℝ := fun T => (1593297533/74088000)+(20/441)*T
  let R : ℝ→ℝ := fun T => (4249415/197568)+(1/42)*T
  have hL : Continuous L := by
    dsimp [L]
    exact continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const.add (continuous_const.mul continuous_id)
  refine covered_right_separator_of_graphs
    (fun arc ha t ht c hx hT hc => BoundedSeparatorB20_excluded ha ht hx hT (coreClosure_mono hu hc)) hL hR (H := 1/14) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (coreClosure_mono hl (interior_subset BoundedSeparatorWitnesses.b20_mem_interior))
    ?_ (y := 1) ?_ ?_ ?_
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB20.arc0,by simp [BoundedSeparatorB20_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB20.arc0,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB20.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB20.arc1,by simp [BoundedSeparatorB20_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB20.arc1,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB20.arc1]
  · intro t ht c hx hT
    refine ⟨BoundedSeparatorB20.arc2,by simp [BoundedSeparatorB20_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [arcX,BoundedSeparatorB20.arc2,L,R]
      ring
    · rw [hT]
      norm_num [arcT,BoundedSeparatorB20.arc2]
      ring
  · norm_num [region,L,R]
  · exact GeometricInputs.unit_circle_subset_coreClosure (by omega) (by simp)
  · norm_num [region,L,R]
  · intro T hT
    dsimp [L]
    nlinarith [hT.1]

end ArithmeticTopology.FiniteCoveredSeparators
