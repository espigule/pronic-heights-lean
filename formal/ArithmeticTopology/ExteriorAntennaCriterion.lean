import ArithmeticTopology.ExteriorAntennaGeometry
import ArithmeticTopology.FrameworkExteriorLiteral
import ArithmeticTopology.WholePlaneLocalConnectedness

/-! The exact open-exterior core-and-antennae criterion. Connectedness uses the
actual open exterior root locus; local connectedness uses open-subspace
inheritance. Neither conclusion substitutes a closed-exterior space. -/
noncomputable section
open Set
namespace ArithmeticTopology.ExteriorAntennaCriterion
open AntennaDeformation ExteriorAntennaGeometry

theorem connected {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    IsConnected (exteriorCore (h:ℤ)) := by
  obtain ⟨hsub,H,hcont,_,hend,_,hfix⟩:=strong_deformation hh ha hp
  have he:H ∘ (fun z:ℂ=>(1,z)) '' exteriorRoots (h:ℤ) = exteriorCore (h:ℤ) := by
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact hend z hz
    · intro z hz
      exact ⟨z,hsub hz,hfix 1 (by simp) z hz⟩
  rw [←he]
  apply (FrameworkExteriorLiteral.root_open_exterior_connected hh).image _
  exact hcont.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun z hz=>⟨by simp,hz⟩)

theorem locallyConnected {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    LocallyConnectedSpace (exteriorCore (h:ℤ)) :=
  FrameworkExteriorLiteral.open_exterior_locallyConnected
    (WholePlaneLocalConnectedness.core_locallyConnected_of_real_trace hh ha.le (signed_trace hh ha hp))

theorem criterion {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    {x:ℝ | (x:ℂ)∈exteriorCore (h:ℤ)} = Ico (-a) (-1) ∪ Ioc 1 a ∧
    exteriorRoots (h:ℤ)\exteriorCore (h:ℤ) =
      Complex.ofReal '' (Ico (-(h:ℝ)-1) (-a) ∪ Ioc a ((h:ℝ)+1)) ∧
    IsConnected (exteriorCore (h:ℤ)) ∧ LocallyConnectedSpace (exteriorCore (h:ℤ)) ∧
    IsStrongDeformationRetract (exteriorCore (h:ℤ)) (exteriorRoots (h:ℤ)) :=
  ⟨real_trace hh ha hp,two_attachments hh ha hp,connected hh ha hp,
    locallyConnected hh ha hp,strong_deformation hh ha hp⟩

end ArithmeticTopology.ExteriorAntennaCriterion
#print axioms ArithmeticTopology.ExteriorAntennaCriterion.connected
#print axioms ArithmeticTopology.ExteriorAntennaCriterion.locallyConnected
#print axioms ArithmeticTopology.ExteriorAntennaCriterion.criterion
