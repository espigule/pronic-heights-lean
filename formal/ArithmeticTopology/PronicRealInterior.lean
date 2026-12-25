import ArithmeticTopology.RealInteriorTraceAssembly
import ArithmeticTopology.PronicClassification

/-! Exact signed reciprocal real trace of the planar interior for q≥4. -/
noncomputable section
open Set
namespace ArithmeticTopology.PronicRealInterior

theorem real_interior_iff {q : ℕ} (hq : 4≤q) {x : ℝ} :
    (x : ℂ)∈interior (coreClosure ((q : ℤ)*((q : ℤ)-1))) ↔
      (q : ℝ)⁻¹ < |x| ∧ |x|<(q : ℝ) := by
  have hh : 1≤q*(q-1) := by
    have hqm : 1≤q-1 := by omega
    simpa using Nat.mul_le_mul (by omega : 1≤q) hqm
  have hc : ((q*(q-1) : ℕ) : ℤ)=(q : ℤ)*((q : ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  rw [←hc]
  apply RealInteriorTraceAssembly.real_interior_iff hh
    (by exact_mod_cast (show 1<q by omega))
  · intro y hy
    exact PronicRealTrace.real_core_abs_le (by omega : 2≤q) (by simpa only [hc] using hy)
  · intro y hy hyq
    simpa only [hc] using PronicClassification.exterior_interior hq hy hyq

theorem real_interior_trace {q : ℕ} (hq : 4≤q) :
    {x : ℝ | (x : ℂ)∈interior (coreClosure ((q : ℤ)*((q : ℤ)-1)))} =
      Ioo (-(q : ℝ)) (-(q : ℝ)⁻¹) ∪ Ioo (q : ℝ)⁻¹ (q : ℝ) := by
  have hp : 0<(q : ℝ) := by exact_mod_cast (show 0<q by omega)
  have hi : 0<(q : ℝ)⁻¹ := inv_pos.mpr hp
  ext x
  simp only [mem_setOf_eq,real_interior_iff hq,mem_union,mem_Ioo]
  rw [abs_lt]
  constructor
  · rintro ⟨hl,hlo,hhi⟩
    rcases lt_abs.mp hl with hpos|hneg
    · exact Or.inr ⟨hpos,hhi⟩
    · exact Or.inl ⟨hlo,by linarith⟩
  · rintro (⟨hlo,hhi⟩|⟨hlo,hhi⟩)
    · exact ⟨lt_abs.mpr (Or.inr (by linarith)),hlo,by linarith⟩
    · exact ⟨lt_abs.mpr (Or.inl hlo),by linarith,hhi⟩

end ArithmeticTopology.PronicRealInterior
#print axioms ArithmeticTopology.PronicRealInterior.real_interior_iff
#print axioms ArithmeticTopology.PronicRealInterior.real_interior_trace
