import ArithmeticTopology.RealInteriorTraceAssembly
import ArithmeticTopology.HeightTwoClassification
import ArithmeticTopology.HeightTwoBufferedReturn

/-! Exact real trace of the planar interior at height two. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoRealInterior
open TribonacciParameter

theorem exterior_interior {x : ℝ} (hx : 1<x) (hr : x<rho) :
    (x : ℂ)∈interior (coreClosure 2) := by
  by_cases hs : x≤433/250
  · apply WholePlaneGeometry.annulus_mem_interior_core (h:=2) (by norm_num)
    · simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      norm_num
      nlinarith
    · simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
      norm_num
      nlinarith
  · have hl : (433 : ℝ)/250≤x := (lt_of_not_ge hs).le
    obtain ⟨ds,hd,he⟩ := HeightTwoTribonacciEntry.entry rho_spec.2.2 rho_spec.1 rho_spec.2.1 hl hr
    apply HeightTwoStrictPersistence.of_entry hx _ ds hd he
    apply HeightTwoBufferedReturn.return_at
    · norm_num
      exact hl
    · norm_num
      exact le_trans hr.le rho_bounds.2.1.le

theorem real_interior_iff {x : ℝ} :
    (x : ℂ)∈interior (coreClosure 2) ↔ rho⁻¹ < |x| ∧ |x|<rho := by
  exact RealInteriorTraceAssembly.real_interior_iff (h:=2) (by norm_num)
    rho_bounds.2.2.1 (fun _ hc=>TribonacciParameter.real_core_abs_le hc)
    (fun _ hx hr=>exterior_interior hx hr)

theorem real_interior_trace :
    {x : ℝ | (x : ℂ)∈interior (coreClosure 2)} =
      Ioo (-rho) (-rho⁻¹) ∪ Ioo rho⁻¹ rho := by
  have hp : 0<rho := lt_trans zero_lt_one rho_bounds.2.2.1
  have hi : 0<rho⁻¹ := inv_pos.mpr hp
  ext x
  simp only [mem_setOf_eq,real_interior_iff,mem_union,mem_Ioo]
  rw [abs_lt]
  constructor
  · rintro ⟨hl,hlo,hhi⟩
    rcases lt_abs.mp hl with hp|hn
    · exact Or.inr ⟨hp,hhi⟩
    · exact Or.inl ⟨hlo,by linarith⟩
  · rintro (⟨hlo,hhi⟩|⟨hlo,hhi⟩)
    · exact ⟨lt_abs.mpr (Or.inr (by linarith)),hlo,by linarith⟩
    · exact ⟨lt_abs.mpr (Or.inl hlo),by linarith,hhi⟩

end ArithmeticTopology.HeightTwoRealInterior
#print axioms ArithmeticTopology.HeightTwoRealInterior.exterior_interior
#print axioms ArithmeticTopology.HeightTwoRealInterior.real_interior_iff
#print axioms ArithmeticTopology.HeightTwoRealInterior.real_interior_trace
