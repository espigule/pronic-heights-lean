import ArithmeticTopology.FiniteUniformWitnesses
import ArithmeticTopology.BoundedUniformModel

noncomputable section
namespace ArithmeticTopology.FiniteUniformWitnessGeometry
open BoundedUniformModel

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q22_witness :
    ((X 22 (26629/32000) 0 : ℝ) : ℂ) ∈ interior (coreClosure 482) ∧
    -(1/8 : ℝ)+1/16 < (26629/32000 : ℝ) ∧ (26629/32000 : ℝ) < 17/16 := by
  have hx : X 22 (26629/32000) 0 = (766863479/34073600 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q22_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q23_witness :
    ((X 23 (-1051/1600) 0 : ℝ) : ℂ) ∈ interior (coreClosure 527) ∧
    -(7/8 : ℝ)+1/16 < (-1051/1600 : ℝ) ∧ (-1051/1600 : ℝ) < 17/16 := by
  have hx : X 23 (-1051/1600) 0 = (915134579/38934400 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q23_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q24_witness :
    ((X 24 (-2539/16000) 0 : ℝ) : ℂ) ∈ interior (coreClosure 574) ∧
    -(5/8 : ℝ)+1/16 < (-2539/16000 : ℝ) ∧ (-2539/16000 : ℝ) < 17/16 := by
  have hx : X 24 (-2539/16000) 0 = (5420062321/221184000 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q24_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q25_witness :
    ((X 25 (8/25) 0 : ℝ) : ℂ) ∈ interior (coreClosure 623) ∧
    -(3/8 : ℝ)+1/16 < (8/25 : ℝ) ∧ (8/25 : ℝ) < 17/16 := by
  have hx : X 25 (8/25) 0 = (637623613/25000000 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q25_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q26_witness :
    ((X 26 (1403/1600) 0 : ℝ) : ℂ) ∈ interior (coreClosure 674) ∧
    -(1/8 : ℝ)+1/16 < (1403/1600 : ℝ) ∧ (1403/1600 : ℝ) < 17/16 := by
  have hx : X 26 (1403/1600) 0 = (745366861/28121600 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q26_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q27_witness :
    ((X 27 (-67/100) 0 : ℝ) : ℂ) ∈ interior (coreClosure 727) ∧
    -(7/8 : ℝ)+1/16 < (-67/100 : ℝ) ∧ (-67/100 : ℝ) < 17/16 := by
  have hx : X 27 (-67/100) 0 = (34647061/1259712 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q27_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q28_witness :
    ((X 28 (5443/16000) 0 : ℝ) : ℂ) ∈ interior (coreClosure 782) ∧
    -(5/8 : ℝ)+1/16 < (5443/16000 : ℝ) ∧ (5443/16000 : ℝ) < 17/16 := by
  have hx : X 28 (5443/16000) 0 = (10011669009/351232000 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q28_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q29_witness :
    ((X 29 (5241/16000) 0 : ℝ) : ℂ) ∈ interior (coreClosure 839) ∧
    -(3/8 : ℝ)+1/16 < (5241/16000 : ℝ) ∧ (5241/16000 : ℝ) < 17/16 := by
  have hx : X 29 (5241/16000) 0 = (23026552007/780448000 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q29_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q30_witness :
    ((X 30 (1349/1600) 0 : ℝ) : ℂ) ∈ interior (coreClosure 898) ∧
    -(1/8 : ℝ)+1/16 < (1349/1600 : ℝ) ∧ (1349/1600 : ℝ) < 17/16 := by
  have hx : X 30 (1349/1600) 0 = (1317790111/43200000 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q30_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q31_witness :
    ((X 31 (-2177/3200) 0 : ℝ) : ℂ) ∈ interior (coreClosure 959) ∧
    -(7/8 : ℝ)+1/16 < (-2177/3200 : ℝ) ∧ (-2177/3200 : ℝ) < 17/16 := by
  have hx : X 31 (-2177/3200) 0 = (6006534967/190662400 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q31_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q32_witness :
    ((X 32 (-289/1600) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1022) ∧
    -(5/8 : ℝ)+1/16 < (-289/1600 : ℝ) ∧ (-289/1600 : ℝ) < 17/16 := by
  have hx : X 32 (-289/1600) 0 = (170412709/5242880 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q32_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q33_witness :
    ((X 33 (5087/16000) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1087) ∧
    -(3/8 : ℝ)+1/16 < (5087/16000 : ℝ) ∧ (5087/16000 : ℝ) < 17/16 := by
  have hx : X 33 (5087/16000) 0 = (38528784197/1149984000 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q33_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q34_witness :
    ((X 34 (2743/3200) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1154) ∧
    -(1/8 : ℝ)+1/16 < (2743/3200 : ℝ) ∧ (2743/3200 : ℝ) < 17/16 := by
  have hx : X 34 (2743/3200) 0 = (2169823969/62886400 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q34_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q35_witness :
    ((X 35 (-2201/3200) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1223) ∧
    -(7/8 : ℝ)+1/16 < (-2201/3200 : ℝ) ∧ (-2201/3200 : ℝ) < 17/16 := by
  have hx : X 35 (-2201/3200) 0 = (9742066267/274400000 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q35_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q36_witness :
    ((X 36 (-151/800) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1294) ∧
    -(5/8 : ℝ)+1/16 < (-151/800 : ℝ) ∧ (-151/800 : ℝ) < 17/16 := by
  have hx : X 36 (-151/800) 0 = (2724953891/74649600 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q36_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q37_witness :
    ((X 37 (2483/8000) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1367) ∧
    -(3/8 : ℝ)+1/16 < (2483/8000 : ℝ) ∧ (2483/8000 : ℝ) < 17/16 := by
  have hx : X 37 (2483/8000) 0 = (6078903231/162089600 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q37_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q38_witness :
    ((X 38 (2707/3200) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1442) ∧
    -(1/8 : ℝ)+1/16 < (2707/3200 : ℝ) ∧ (2707/3200 : ℝ) < 17/16 := by
  have hx : X 38 (2707/3200) 0 = (845104297/21948800 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q38_mem_interior

/-- The rational witness lies inside the displayed uniform barrier chart. -/
theorem q39_witness :
    ((X 39 (-1111/1600) 0 : ℝ) : ℂ) ∈ interior (coreClosure 1519) ∧
    -(7/8 : ℝ)+1/16 < (-1111/1600 : ℝ) ∧ (-1111/1600 : ℝ) < 17/16 := by
  have hx : X 39 (-1111/1600) 0 = (7498465943/189820800 : ℝ) := by norm_num [X]
  rw [hx]
  refine ⟨?_,by norm_num,by norm_num⟩
  norm_num
  exact FiniteUniformWitnesses.q39_mem_interior

/-- Every integer q from22 through39 has a genuine core point strictly inside
its uniform bounded-separator chart. The fractional-part parameter is exact. -/
theorem finite_witness {q : ℤ} (hl : 22 ≤ q) (hr : q ≤ 39) {C : ℝ}
    (hC : C = 3*(q:ℝ)/4+5/8-Int.floor (3*(q:ℝ)/4+5/8)) :
    ∃ v : ℝ, ((X (q:ℝ) v 0 : ℝ) : ℂ) ∈ interior (coreClosure (q^2-2)) ∧
      -C+1/16 < v ∧ v < 17/16 := by
  interval_cases q
  · norm_num at hC
    subst C
    refine ⟨26629/32000,?_⟩
    norm_num
    simpa only [neg_div] using q22_witness.1
  · norm_num at hC
    subst C
    refine ⟨-1051/1600,?_⟩
    norm_num
    simpa only [neg_div] using q23_witness.1
  · norm_num at hC
    subst C
    refine ⟨-2539/16000,?_⟩
    norm_num
    simpa only [neg_div] using q24_witness.1
  · norm_num at hC
    subst C
    refine ⟨8/25,?_⟩
    norm_num
    simpa only [neg_div] using q25_witness.1
  · norm_num at hC
    subst C
    refine ⟨1403/1600,?_⟩
    norm_num
    simpa only [neg_div] using q26_witness.1
  · norm_num at hC
    subst C
    refine ⟨-67/100,?_⟩
    norm_num
    simpa only [neg_div] using q27_witness.1
  · norm_num at hC
    subst C
    refine ⟨5443/16000,?_⟩
    norm_num
    simpa only [neg_div] using q28_witness.1
  · norm_num at hC
    subst C
    refine ⟨5241/16000,?_⟩
    norm_num
    simpa only [neg_div] using q29_witness.1
  · norm_num at hC
    subst C
    refine ⟨1349/1600,?_⟩
    norm_num
    simpa only [neg_div] using q30_witness.1
  · norm_num at hC
    subst C
    refine ⟨-2177/3200,?_⟩
    norm_num
    simpa only [neg_div] using q31_witness.1
  · norm_num at hC
    subst C
    refine ⟨-289/1600,?_⟩
    norm_num
    simpa only [neg_div] using q32_witness.1
  · norm_num at hC
    subst C
    refine ⟨5087/16000,?_⟩
    norm_num
    simpa only [neg_div] using q33_witness.1
  · norm_num at hC
    subst C
    refine ⟨2743/3200,?_⟩
    norm_num
    simpa only [neg_div] using q34_witness.1
  · norm_num at hC
    subst C
    refine ⟨-2201/3200,?_⟩
    norm_num
    simpa only [neg_div] using q35_witness.1
  · norm_num at hC
    subst C
    refine ⟨-151/800,?_⟩
    norm_num
    simpa only [neg_div] using q36_witness.1
  · norm_num at hC
    subst C
    refine ⟨2483/8000,?_⟩
    norm_num
    simpa only [neg_div] using q37_witness.1
  · norm_num at hC
    subst C
    refine ⟨2707/3200,?_⟩
    norm_num
    simpa only [neg_div] using q38_witness.1
  · norm_num at hC
    subst C
    refine ⟨-1111/1600,?_⟩
    norm_num
    simpa only [neg_div] using q39_witness.1

end ArithmeticTopology.FiniteUniformWitnessGeometry
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q22_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q23_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q24_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q25_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q26_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q27_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q28_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q29_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q30_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q31_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q32_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q33_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q34_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q35_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q36_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q37_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q38_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.q39_witness
#print axioms ArithmeticTopology.FiniteUniformWitnessGeometry.finite_witness
