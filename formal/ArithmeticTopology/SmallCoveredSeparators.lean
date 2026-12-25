import ArithmeticTopology.CoveredGraphSeparator
import ArithmeticTopology.SmallSeparatorInteriorWitnesses
import ArithmeticTopology.SmallDiskRightSeparators

noncomputable section
namespace ArithmeticTopology.SmallCoveredSeparators
open GraphSeparatorGeometry BoundedEscapeChecker CoveredGraphSeparator FiniteArcInventory

theorem height3_covered_of_witness {c:ℂ} (hc:c∈coreClosure 3)
    (hT:c.im^2<(1/20)) (hx:(2209/1000)+(9/10)*c.im^2<c.re) (hr:c.re<(23/10)) :
    HasCoveredRightSeparator 3 SmallSeparatorBarrier4_arcs := by
  let L : ℝ→ℝ := fun T => (2209/1000)+(9/10)*T
  let R : ℝ→ℝ := fun _ => (23/10)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorBarrier4_excluded ha ht hx hT) hL hR (H:=1/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier4.arc0,by simp [SmallSeparatorBarrier4_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier4.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier4.arc0]
      ring
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier4.arc1,by simp [SmallSeparatorBarrier4_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier4.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier4.arc1]
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier4.arc2,by simp [SmallSeparatorBarrier4_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier4.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier4.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]


theorem height4_covered_of_witness {c:ℂ} (hc:c∈coreClosure 4)
    (hT:c.im^2<(2/25)) (hx:(2551/1000)+(33/50)*c.im^2<c.re) (hr:c.re<(131/50)) :
    HasCoveredRightSeparator 4 SmallSeparatorBarrier5_arcs := by
  let L : ℝ→ℝ := fun T => (2551/1000)+(33/50)*T
  let R : ℝ→ℝ := fun _ => (131/50)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorBarrier5_excluded ha ht hx hT) hL hR (H:=2/25) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier5.arc0,by simp [SmallSeparatorBarrier5_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier5.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier5.arc0]
      ring
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier5.arc1,by simp [SmallSeparatorBarrier5_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier5.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier5.arc1]
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier5.arc2,by simp [SmallSeparatorBarrier5_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier5.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier5.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]


theorem height5_covered_of_witness {c:ℂ} (hc:c∈coreClosure 5)
    (hT:c.im^2<(1/2)) (hx:(71/25)+(9/20)*c.im^2<c.re) (hr:c.re<(16/5)) :
    HasCoveredRightSeparator 5 SmallSeparatorBarrier6_arcs := by
  let L : ℝ→ℝ := fun T => (71/25)+(9/20)*T
  let R : ℝ→ℝ := fun _ => (16/5)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorBarrier6_excluded ha ht hx hT) hL hR (H:=1/2) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier6.arc0,by simp [SmallSeparatorBarrier6_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier6.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier6.arc0]
      ring
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier6.arc1,by simp [SmallSeparatorBarrier6_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier6.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier6.arc1]
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier6.arc2,by simp [SmallSeparatorBarrier6_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier6.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier6.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]


theorem height8_covered_of_witness {c:ℂ} (hc:c∈coreClosure 8)
    (hT:c.im^2<(2/5)) (hx:(683/200)+(2/5)*c.im^2<c.re) (hr:c.re<(18/5)) :
    HasCoveredRightSeparator 8 SmallSeparatorBarrier9_arcs := by
  let L : ℝ→ℝ := fun T => (683/200)+(2/5)*T
  let R : ℝ→ℝ := fun _ => (18/5)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorBarrier9_excluded ha ht hx hT) hL hR (H:=2/5) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier9.arc0,by simp [SmallSeparatorBarrier9_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier9.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier9.arc0]
      ring
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier9.arc1,by simp [SmallSeparatorBarrier9_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier9.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier9.arc1]
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier9.arc2,by simp [SmallSeparatorBarrier9_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier9.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier9.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]


theorem height9_covered_of_witness {c:ℂ} (hc:c∈coreClosure 9)
    (hT:c.im^2<(3/100)) (hx:(7057/2000)+(14/25)*c.im^2<c.re) (hr:c.re<(73/20)) :
    HasCoveredRightSeparator 9 SmallSeparatorBarrier10_arcs := by
  let L : ℝ→ℝ := fun T => (7057/2000)+(14/25)*T
  let R : ℝ→ℝ := fun _ => (73/20)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorBarrier10_excluded ha ht hx hT) hL hR (H:=3/100) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ hc ⟨hT,hx,hr⟩ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier10.arc0,by simp [SmallSeparatorBarrier10_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier10.arc0]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier10.arc0]
      ring
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier10.arc1,by simp [SmallSeparatorBarrier10_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier10.arc1]
      ring
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier10.arc1]
  · intro t ht z hz hTz
    refine ⟨SmallSeparatorBarrier10.arc2,by simp [SmallSeparatorBarrier10_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hz]
      norm_num [L,R,arcX,SmallSeparatorBarrier10.arc2]
    · rw [hTz]
      norm_num [arcT,SmallSeparatorBarrier10.arc2]
      ring
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem s14_covered : HasCoveredRightSeparator 13 SmallSeparatorS14_arcs := by
  let L : ℝ→ℝ := fun T => (101/25)+(9/20)*T
  let R : ℝ→ℝ := fun _ => 17/4
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorS14_excluded ha ht hx hT) hL hR (H := 1/4) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s14_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS14.arc0,by simp [SmallSeparatorS14_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS14.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS14.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS14.arc1,by simp [SmallSeparatorS14_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS14.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS14.arc1]
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS14.arc2,by simp [SmallSeparatorS14_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS14.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS14.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]


theorem s15_covered : HasCoveredRightSeparator 14 SmallSeparatorS15_arcs := by
  let L : ℝ→ℝ := fun T => (441/100)+(8/25)*T
  let R : ℝ→ℝ := fun _ => 4477/1000
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorS15_excluded ha ht hx hT) hL hR (H := 3/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s15_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS15.arc0,by simp [SmallSeparatorS15_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS15.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS15.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS15.arc1,by simp [SmallSeparatorS15_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS15.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS15.arc1]
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS15.arc2,by simp [SmallSeparatorS15_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS15.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS15.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]


theorem s16_covered : HasCoveredRightSeparator 15 SmallSeparatorS16_arcs := by
  let L : ℝ→ℝ := fun T => (111/25)+(1/4)*T
  let R : ℝ→ℝ := fun _ => 47/10
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorS16_excluded ha ht hx hT) hL hR (H := 9/20) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s16_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS16.arc0,by simp [SmallSeparatorS16_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS16.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS16.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS16.arc1,by simp [SmallSeparatorS16_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS16.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS16.arc1]
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS16.arc2,by simp [SmallSeparatorS16_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS16.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS16.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]


theorem s17_covered : HasCoveredRightSeparator 16 SmallSeparatorS17_arcs := by
  let L : ℝ→ℝ := fun T => (4531/1000)+(2/5)*T
  let R : ℝ→ℝ := fun _ => 227/50
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine covered_right_separator_of_graphs
    (fun arc ha t ht z hx hT => SmallSeparatorS17_excluded ha ht hx hT) hL hR (H := 1/100) (by norm_num) (by norm_num [L,R])
    ?_ ?_ ?_ (interior_subset SmallSeparatorInteriorWitnesses.s17_mem_interior)
    ?_ (y := 1) (GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)) ?_ ?_
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS17.arc0,by simp [SmallSeparatorS17_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS17.arc0]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS17.arc0]
      ring
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS17.arc1,by simp [SmallSeparatorS17_arcs],t,⟨ht.1,ht.2⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS17.arc1]
      ring
    · rw [hT]
      norm_num [arcT,SmallSeparatorS17.arc1]
  · intro t ht c hx hT
    refine ⟨SmallSeparatorS17.arc2,by simp [SmallSeparatorS17_arcs],1-t,⟨(by linarith [ht.2]),(by linarith [ht.1])⟩,?_,?_⟩
    · rw [hx]
      norm_num [L,R,arcX,SmallSeparatorS17.arc2]
    · rw [hT]
      norm_num [arcT,SmallSeparatorS17.arc2]
      ring
  · norm_num [region,L,R]
  · norm_num [region,L,R]
  · intro t ht
    dsimp [L]
    nlinarith [ht.1]

theorem height3_covered : HasCoveredRightSeparator 3 SmallSeparatorBarrier4_arcs := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness4.exists_core_in_region
  exact height3_covered_of_witness hc hT hL hR

theorem height4_covered : HasCoveredRightSeparator 4 SmallSeparatorBarrier5_arcs := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness5.exists_core_in_region
  exact height4_covered_of_witness hc hT hL hR

theorem height5_covered : HasCoveredRightSeparator 5 SmallSeparatorBarrier6_arcs := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness6.exists_core_in_region
  exact height5_covered_of_witness hc hT hL hR

theorem height8_covered : HasCoveredRightSeparator 8 SmallSeparatorBarrier9_arcs := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness9.exists_core_in_region
  exact height8_covered_of_witness hc hT hL hR

theorem height9_covered : HasCoveredRightSeparator 9 SmallSeparatorBarrier10_arcs := by
  obtain ⟨c,hc,hT,hL,hR⟩ := PolynomialWitness10.exists_core_in_region
  exact height9_covered_of_witness hc hT hL hR

end ArithmeticTopology.SmallCoveredSeparators
