import ArithmeticTopology.Classification
import ArithmeticTopology.GeometricInputs
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set
namespace ArithmeticTopology.ReciprocalComponentGeometry
open Classification

theorem circle_subset_exterior_central {h:ℤ} (hh:1≤h) :
    {z:ℂ | ‖z‖=1} ⊆ connectedComponentIn (closedExteriorCore h) (1:ℂ) := by
  apply GeometricInputs.unit_circle_isConnected.isPreconnected.subset_connectedComponentIn
  · simp
  · intro z hz
    exact ⟨GeometricInputs.unit_circle_subset_coreClosure hh hz,hz.ge⟩

theorem fold_component_subset {h:ℤ} (hh:1≤h) {z:ℂ} (hz:z∈closedExteriorCore h) :
    outwardFold '' connectedComponentIn (coreClosure h) z ⊆
      connectedComponentIn (closedExteriorCore h) z := by
  have hc : ContinuousOn outwardFold (connectedComponentIn (coreClosure h) z) :=
    (continuousOn_outwardFold (zero_not_mem_core (by omega))).mono (connectedComponentIn_subset _ _)
  apply (isPreconnected_connectedComponentIn.image outwardFold hc).subset_connectedComponentIn
  · exact ⟨z,mem_connectedComponentIn hz.1,if_pos hz.2⟩
  · rintro _ ⟨w,hw,rfl⟩
    rw [←outwardFold_image_core (by omega)]
    exact mem_image_of_mem _ (connectedComponentIn_subset _ _ hw)

/-- A noncentral exterior component cannot cross the unit circle after reciprocal gluing. -/
theorem noncentral_norm_gt_one {h:ℤ} (hh:1≤h) {z:ℂ} (hz:z∈closedExteriorCore h)
    (hc:connectedComponentIn (closedExteriorCore h) z ≠
      connectedComponentIn (closedExteriorCore h) (1:ℂ))
    {w:ℂ} (hw:w∈connectedComponentIn (coreClosure h) z) : 1<‖w‖ := by
  by_contra hn
  have hn':‖w‖≤1 := le_of_not_gt hn
  obtain ⟨v,hv,hvn⟩ := isPreconnected_connectedComponentIn.intermediate_value
    hw (mem_connectedComponentIn hz.1) continuous_norm.continuousOn ⟨hn',hz.2⟩
  have hv1 : v∈connectedComponentIn (closedExteriorCore h) (1:ℂ) :=
    circle_subset_exterior_central hh hvn
  have hvz : v∈connectedComponentIn (closedExteriorCore h) z := by
    have hm := fold_component_subset hh hz (mem_image_of_mem outwardFold hv)
    simpa only [outwardFold,if_pos hvn.ge] using hm
  exact hc ((connectedComponentIn_eq hvz).trans (connectedComponentIn_eq hv1).symm)

/-- Every noncentral component on the closed exterior side remains exactly
one whole-plane core component. -/
theorem noncentral_component_eq {h:ℤ} (hh:1≤h) {z:ℂ} (hz:z∈closedExteriorCore h)
    (hc:connectedComponentIn (closedExteriorCore h) z ≠
      connectedComponentIn (closedExteriorCore h) (1:ℂ)) :
    connectedComponentIn (coreClosure h) z = connectedComponentIn (closedExteriorCore h) z := by
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz.1)
    intro w hw
    exact ⟨connectedComponentIn_subset _ _ hw,(noncentral_norm_gt_one hh hz hc hw).le⟩
  · exact connectedComponentIn_mono z (fun _ hw=>hw.1)

/-- Inversion carries every actual whole-plane core component onto the
component of the reciprocal base point. -/
theorem inverse_component {h:ℤ} (hh:0≤h) {z:ℂ} (hz:z∈coreClosure h) :
    (fun w:ℂ => w⁻¹) '' connectedComponentIn (coreClosure h) z =
      connectedComponentIn (coreClosure h) z⁻¹ := by
  have sub (z:ℂ) (hz:z∈coreClosure h) :
      (fun w:ℂ => w⁻¹) '' connectedComponentIn (coreClosure h) z ⊆
        connectedComponentIn (coreClosure h) z⁻¹ := by
    apply (isPreconnected_connectedComponentIn.image (fun w:ℂ => w⁻¹)
      (continuousOn_inv₀.mono (fun w hw he=>zero_not_mem_core hh (he ▸ connectedComponentIn_subset _ _ hw)))).subset_connectedComponentIn
    · exact mem_image_of_mem _ (mem_connectedComponentIn hz)
    · rintro _ ⟨w,hw,rfl⟩
      exact (coreClosure_inv_iff h w).mpr (connectedComponentIn_subset _ _ hw)
  apply Subset.antisymm (sub z hz)
  intro w hw
  refine ⟨w⁻¹,?_,inv_inv w⟩
  have hs := sub z⁻¹ ((coreClosure_inv_iff h z).mpr hz) (mem_image_of_mem (fun w:ℂ => w⁻¹) hw)
  simpa only [inv_inv] using hs
end ArithmeticTopology.ReciprocalComponentGeometry
#print axioms ArithmeticTopology.ReciprocalComponentGeometry.circle_subset_exterior_central
#print axioms ArithmeticTopology.ReciprocalComponentGeometry.fold_component_subset
#print axioms ArithmeticTopology.ReciprocalComponentGeometry.noncentral_norm_gt_one
#print axioms ArithmeticTopology.ReciprocalComponentGeometry.noncentral_component_eq
#print axioms ArithmeticTopology.ReciprocalComponentGeometry.inverse_component
