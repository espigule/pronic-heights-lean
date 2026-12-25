import ArithmeticTopology.UniformBoundedWitness
import ArithmeticTopology.BoundedUniformC1
import ArithmeticTopology.BoundedUniformC3
import ArithmeticTopology.BoundedUniformC5
import ArithmeticTopology.BoundedUniformC7

/-! The unconditional actual three-digit interior witness for everyq≥40. -/
noncomputable section
namespace ArithmeticTopology.UniformBoundedWitnessFamily
open BoundedUniformModel BoundedUniformPrefix BoundedUniformGuards

theorem large_witness {q : ℕ} (hq : 40≤q) :
    ∃ v : ℝ, (X q v 0 : ℂ)∈interior (coreClosure ((q:ℤ)^2-3)) ∧
      -residue q+1/16<v ∧ v<17/16 := by
  have hqr : (40:ℝ)≤q := by exact_mod_cast hq
  have hq22 : 22≤q := by omega
  rcases residue_cases (q:ℤ) with hC|hC|hC|hC
  · refine ⟨1-3/2*(1/8:ℝ),?_,by rw [hC]; norm_num,by norm_num⟩
    apply UniformBoundedWitness.interior_of_trace_guards hq22 (by norm_num) (by norm_num)
    · exact C1_8_witness_lens hqr
    · rw [hC]; exact C1_8_witness_V_upper hqr
    · rw [hC]; exact C1_8_witness_V_lower hqr
    · rw [hC]; exact C1_8_witness_S_upper hqr
    · rw [hC]; exact C1_8_witness_S_lower hqr
  · refine ⟨1-3/2*(3/8:ℝ),?_,by rw [hC]; norm_num,by norm_num⟩
    apply UniformBoundedWitness.interior_of_trace_guards hq22 (by norm_num) (by norm_num)
    · exact C3_8_witness_lens hqr
    · rw [hC]; exact C3_8_witness_V_upper hqr
    · rw [hC]; exact C3_8_witness_V_lower hqr
    · rw [hC]; exact C3_8_witness_S_upper hqr
    · rw [hC]; exact C3_8_witness_S_lower hqr
  · refine ⟨1-3/2*(5/8:ℝ),?_,by rw [hC]; norm_num,by norm_num⟩
    apply UniformBoundedWitness.interior_of_trace_guards hq22 (by norm_num) (by norm_num)
    · exact C5_8_witness_lens hqr
    · rw [hC]; exact C5_8_witness_V_upper hqr
    · rw [hC]; exact C5_8_witness_V_lower hqr
    · rw [hC]; exact C5_8_witness_S_upper hqr
    · rw [hC]; exact C5_8_witness_S_lower hqr
  · refine ⟨1-3/2*(7/8:ℝ),?_,by rw [hC]; norm_num,by norm_num⟩
    apply UniformBoundedWitness.interior_of_trace_guards hq22 (by norm_num) (by norm_num)
    · exact C7_8_witness_lens hqr
    · rw [hC]; exact C7_8_witness_V_upper hqr
    · rw [hC]; exact C7_8_witness_V_lower hqr
    · rw [hC]; exact C7_8_witness_S_upper hqr
    · rw [hC]; exact C7_8_witness_S_lower hqr

end ArithmeticTopology.UniformBoundedWitnessFamily
#print axioms ArithmeticTopology.UniformBoundedWitnessFamily.large_witness
