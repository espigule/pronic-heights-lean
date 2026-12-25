import ArithmeticTopology.LiteralGraphRegions
import ArithmeticTopology.SmallSeparatorInteriorWitnesses
import ArithmeticTopology.SmallDiskRightSeparators

noncomputable section
namespace ArithmeticTopology.LiteralSmallRegions
open GraphSeparatorGeometry BoundedEscapeChecker CoveredGraphSeparator FiniteArcInventory LiteralGraphRegions

theorem height3_region_of_witness {c:ℂ} (hc:c∈coreClosure 3)
    (hT:c.im^2<(1/20)) (hx:(2209/1000)+(9/10)*c.im^2<c.re) (hr:c.re<(23/10)) :
    Disjoint (frontier (region (fun T=>(2209/1000)+(9/10)*T) (fun _=>(23/10)) (1/20))) (coreClosure 3) ∧
      ∃z∈coreClosure 3,z∈region (fun T=>(2209/1000)+(9/10)*T) (fun _=>(23/10)) (1/20) := by
  let L : ℝ→ℝ := fun T => (2209/1000)+(9/10)*T
  let R : ℝ→ℝ := fun _ => (23/10)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine region_facts_of_graphs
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


theorem height4_region_of_witness {c:ℂ} (hc:c∈coreClosure 4)
    (hT:c.im^2<(2/25)) (hx:(2551/1000)+(33/50)*c.im^2<c.re) (hr:c.re<(131/50)) :
    Disjoint (frontier (region (fun T=>(2551/1000)+(33/50)*T) (fun _=>(131/50)) (2/25))) (coreClosure 4) ∧
      ∃z∈coreClosure 4,z∈region (fun T=>(2551/1000)+(33/50)*T) (fun _=>(131/50)) (2/25) := by
  let L : ℝ→ℝ := fun T => (2551/1000)+(33/50)*T
  let R : ℝ→ℝ := fun _ => (131/50)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine region_facts_of_graphs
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


theorem height5_region_of_witness {c:ℂ} (hc:c∈coreClosure 5)
    (hT:c.im^2<(1/2)) (hx:(71/25)+(9/20)*c.im^2<c.re) (hr:c.re<(16/5)) :
    Disjoint (frontier (region (fun T=>(71/25)+(9/20)*T) (fun _=>(16/5)) (1/2))) (coreClosure 5) ∧
      ∃z∈coreClosure 5,z∈region (fun T=>(71/25)+(9/20)*T) (fun _=>(16/5)) (1/2) := by
  let L : ℝ→ℝ := fun T => (71/25)+(9/20)*T
  let R : ℝ→ℝ := fun _ => (16/5)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine region_facts_of_graphs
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


theorem height8_region_of_witness {c:ℂ} (hc:c∈coreClosure 8)
    (hT:c.im^2<(2/5)) (hx:(683/200)+(2/5)*c.im^2<c.re) (hr:c.re<(18/5)) :
    Disjoint (frontier (region (fun T=>(683/200)+(2/5)*T) (fun _=>(18/5)) (2/5))) (coreClosure 8) ∧
      ∃z∈coreClosure 8,z∈region (fun T=>(683/200)+(2/5)*T) (fun _=>(18/5)) (2/5) := by
  let L : ℝ→ℝ := fun T => (683/200)+(2/5)*T
  let R : ℝ→ℝ := fun _ => (18/5)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine region_facts_of_graphs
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


theorem height9_region_of_witness {c:ℂ} (hc:c∈coreClosure 9)
    (hT:c.im^2<(3/100)) (hx:(7057/2000)+(14/25)*c.im^2<c.re) (hr:c.re<(73/20)) :
    Disjoint (frontier (region (fun T=>(7057/2000)+(14/25)*T) (fun _=>(73/20)) (3/100))) (coreClosure 9) ∧
      ∃z∈coreClosure 9,z∈region (fun T=>(7057/2000)+(14/25)*T) (fun _=>(73/20)) (3/100) := by
  let L : ℝ→ℝ := fun T => (7057/2000)+(14/25)*T
  let R : ℝ→ℝ := fun _ => (73/20)
  have hL : Continuous L := continuous_const.add (continuous_const.mul continuous_id)
  have hR : Continuous R := continuous_const
  refine region_facts_of_graphs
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

theorem height3_region : Disjoint (frontier (region (fun T=>(2209/1000)+(9/10)*T) (fun _=>(23/10)) (1/20))) (coreClosure 3) ∧
      ∃z∈coreClosure 3,z∈region (fun T=>(2209/1000)+(9/10)*T) (fun _=>(23/10)) (1/20) := by
  obtain ⟨z,hz,hT,hx,hr⟩ := PolynomialWitness4.exists_core_in_region
  exact height3_region_of_witness hz hT hx hr

theorem height4_region : Disjoint (frontier (region (fun T=>(2551/1000)+(33/50)*T) (fun _=>(131/50)) (2/25))) (coreClosure 4) ∧
      ∃z∈coreClosure 4,z∈region (fun T=>(2551/1000)+(33/50)*T) (fun _=>(131/50)) (2/25) := by
  obtain ⟨z,hz,hT,hx,hr⟩ := PolynomialWitness5.exists_core_in_region
  exact height4_region_of_witness hz hT hx hr

theorem height5_region : Disjoint (frontier (region (fun T=>(71/25)+(9/20)*T) (fun _=>(16/5)) (1/2))) (coreClosure 5) ∧
      ∃z∈coreClosure 5,z∈region (fun T=>(71/25)+(9/20)*T) (fun _=>(16/5)) (1/2) := by
  obtain ⟨z,hz,hT,hx,hr⟩ := PolynomialWitness6.exists_core_in_region
  exact height5_region_of_witness hz hT hx hr

theorem height8_region : Disjoint (frontier (region (fun T=>(683/200)+(2/5)*T) (fun _=>(18/5)) (2/5))) (coreClosure 8) ∧
      ∃z∈coreClosure 8,z∈region (fun T=>(683/200)+(2/5)*T) (fun _=>(18/5)) (2/5) := by
  obtain ⟨z,hz,hT,hx,hr⟩ := PolynomialWitness9.exists_core_in_region
  exact height8_region_of_witness hz hT hx hr

theorem height9_region : Disjoint (frontier (region (fun T=>(7057/2000)+(14/25)*T) (fun _=>(73/20)) (3/100))) (coreClosure 9) ∧
      ∃z∈coreClosure 9,z∈region (fun T=>(7057/2000)+(14/25)*T) (fun _=>(73/20)) (3/100) := by
  obtain ⟨z,hz,hT,hx,hr⟩ := PolynomialWitness10.exists_core_in_region
  exact height9_region_of_witness hz hT hx hr

end ArithmeticTopology.LiteralSmallRegions
#print axioms ArithmeticTopology.LiteralSmallRegions.height3_region
#print axioms ArithmeticTopology.LiteralSmallRegions.height4_region
#print axioms ArithmeticTopology.LiteralSmallRegions.height5_region
#print axioms ArithmeticTopology.LiteralSmallRegions.height8_region
#print axioms ArithmeticTopology.LiteralSmallRegions.height9_region
