import ArithmeticTopology.ExactCertificateDepths
import ArithmeticTopology.FiniteBarrierFamilies

noncomputable section
namespace ArithmeticTopology.FiniteSymbolicDepth
open Set BoundedEscapeChecker FiniteArcAlgebra ExactCertificateDepths SymmetricFiniteArcs CorePrefixExclusion

/-- The allowed exterior coordinate is z or -z; inside the circle it is 1/z
or -1/z. The count bounds an actual complete inverse-digit escape proof. -/
def HasSymbolicDepth (h bound : ℕ) (z : ℂ) : Prop :=
  ∃c : ℂ,(c=z ∨ c=-z ∨ c=z⁻¹ ∨ c=-(z⁻¹)) ∧
    ∃N≤bound,1<c.re ∧ Escapes h c N (2*c.re,1)

theorem inverse_depth {h bound : ℕ} {z : ℂ} (hz:HasSymbolicDepth h bound z) :
    HasSymbolicDepth h bound z⁻¹ := by
  obtain ⟨c,hc,hN⟩ := hz
  refine ⟨c,?_,hN⟩
  rcases hc with hc|hc|hc|hc
  · exact Or.inr (Or.inr (Or.inl (by simpa using hc)))
  · exact Or.inr (Or.inr (Or.inr (by simpa using hc)))
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)

theorem exterior_depth {arcs:List Arc} {h bound:ℕ} (ha:∀a∈arcs,Valid a)
    (hd:HasDepth h bound arcs) {γ:ℝ→ℂ} (hγ:γ∈exteriorCurves arcs)
    {t:ℝ} (ht:t∈Icc 0 1) : HasSymbolicDepth h bound (γ t) := by
  obtain ⟨a,ha',hmem⟩ := List.mem_flatMap.mp hγ
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hmem
  have hcoords := upperParam_coordinates (ha a ha') ht
  have h0 := hd a ha' t ht (upperParam a t) hcoords.1 hcoords.2
  have h1 : ∃N≤bound,1<(star (upperParam a t)).re ∧
      Escapes h (star (upperParam a t)) N (2*(star (upperParam a t)).re,1) := by
    apply hd a ha' t ht
    · simpa using hcoords.1
    · simpa using hcoords.2
  fin_cases i
  · exact ⟨upperParam a t,Or.inl rfl,h0⟩
  · exact ⟨star (upperParam a t),Or.inl rfl,h1⟩
  · exact ⟨upperParam a t,Or.inr (Or.inl (by simp [reflect])),h0⟩
  · exact ⟨star (upperParam a t),Or.inr (Or.inl (by simp [reflect])),h1⟩

theorem global_depth {arcs:List Arc} {h bound:ℕ} (ha:∀a∈arcs,Valid a)
    (hd:HasDepth h bound arcs) {γ:ℝ→ℂ} (hγ:γ∈globalCurves arcs)
    {t:ℝ} (ht:t∈Icc 0 1) : HasSymbolicDepth h bound (γ t) := by
  rcases List.mem_append.mp hγ with hγ|hγ
  · exact exterior_depth ha hd hγ ht
  · obtain ⟨δ,hδ,rfl⟩ := List.mem_map.mp hγ
    exact inverse_depth (exterior_depth ha hd hδ ht)

end ArithmeticTopology.FiniteSymbolicDepth
