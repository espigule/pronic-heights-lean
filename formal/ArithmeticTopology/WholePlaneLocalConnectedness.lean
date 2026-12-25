import ArithmeticTopology.ParameterLocalConnectedness
import ArithmeticTopology.QuotientLocalConnectedness

/-! Actual local connectedness under reciprocal gluing and antenna retraction. -/
noncomputable section
open Set Metric
namespace ArithmeticTopology.WholePlaneLocalConnectedness
open ParameterDisk AntennaRetraction Classification QuotientLocalConnectedness

theorem closedExteriorRoots_isCompact (h : ℕ) :
    IsCompact (closedExteriorRoots (h:ℤ)) := by
  rw [←inverse_diskRoots]
  exact (diskRoots_isCompact h).image_of_continuousOn
    (continuousOn_inv₀.mono (fun _ hw => diskRoots_nonzero hw))

theorem closedExteriorRoots_locallyConnected {h : ℕ} (hh : 1≤h) :
    LocallyConnectedSpace (closedExteriorRoots (h:ℤ)) := by
  rw [←inverse_diskRoots]
  exact compact_image (diskRoots_isCompact h)
    (ParameterLocalConnectedness.diskRoots_locallyConnected hh) _
    (continuousOn_inv₀.mono (fun _ hw => diskRoots_nonzero hw))

theorem closedExteriorCore_isCompact {h : ℕ} {a : ℝ} (ha : 1≤a)
    (htrace : ∀x:ℝ,1≤|x| → ((x:ℂ)∈coreClosure (h:ℤ) ↔ |x|≤a)) :
    IsCompact (closedExteriorCore (h:ℤ)) := by
  rw [←retract_image ha htrace]
  exact (closedExteriorRoots_isCompact h).image_of_continuousOn (continuousOn_retract ha htrace)

theorem closedExteriorCore_locallyConnected {h : ℕ} (hh : 1≤h) {a : ℝ} (ha : 1≤a)
    (htrace : ∀x:ℝ,1≤|x| → ((x:ℂ)∈coreClosure (h:ℤ) ↔ |x|≤a)) :
    LocallyConnectedSpace (closedExteriorCore (h:ℤ)) := by
  rw [←retract_image ha htrace]
  exact compact_image (closedExteriorRoots_isCompact h)
    (closedExteriorRoots_locallyConnected hh) _ (continuousOn_retract ha htrace)

/-- A complete actual signed real trace implies local connectedness of the
whole reciprocal nonreal-root core, including both antenna attachments. -/
theorem core_locallyConnected_of_real_trace {h : ℕ} (hh : 1≤h) {a : ℝ} (ha : 1≤a)
    (htrace : ∀x:ℝ,1≤|x| → ((x:ℂ)∈coreClosure (h:ℤ) ↔ |x|≤a)) :
    LocallyConnectedSpace (coreClosure (h:ℤ)) := by
  have hC := closedExteriorCore_isCompact ha htrace
  have hL := closedExteriorCore_locallyConnected hh ha htrace
  have hi : ContinuousOn (fun z:ℂ => z⁻¹) (closedExteriorCore (h:ℤ)) := by
    apply continuousOn_inv₀.mono
    intro z hz
    exact norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hz.2)
  rw [core_eq_exterior_union_inverse (by positivity : (0:ℤ)≤h)]
  exact compact_union hC (hC.image_of_continuousOn hi) hL (compact_image hC hL _ hi)

end ArithmeticTopology.WholePlaneLocalConnectedness
#print axioms ArithmeticTopology.WholePlaneLocalConnectedness.closedExteriorRoots_isCompact
#print axioms ArithmeticTopology.WholePlaneLocalConnectedness.closedExteriorRoots_locallyConnected
#print axioms ArithmeticTopology.WholePlaneLocalConnectedness.closedExteriorCore_isCompact
#print axioms ArithmeticTopology.WholePlaneLocalConnectedness.closedExteriorCore_locallyConnected
#print axioms ArithmeticTopology.WholePlaneLocalConnectedness.core_locallyConnected_of_real_trace
