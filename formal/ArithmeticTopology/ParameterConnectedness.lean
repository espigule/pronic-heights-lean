import ArithmeticTopology.ParameterDisk
import ArithmeticTopology.AdjacentPolynomialBridge

/-! Connectedness of the actual full root-parameter locus, proved from
analytic root stability and adjacent-coefficient polynomial identities. -/
noncomputable section
open Set
namespace ArithmeticTopology.ParameterConnectedness
open CoefficientAddresses ParameterDisk SeparatedRootPredicate

/-- The complete compact inner root-parameter locus is connected at every
positive integer coefficient height. -/
theorem diskRoots_connected {h : ℕ} (hh : 1 ≤ h) : IsConnected (diskRoots h) := by
  apply CompactDiskConnected.connected_of_prefix_root_obstruction
    (diskRoots_isCompact h) (fun _ hz => hz.2.2)
    (unit_circle_subset_diskRoots hh)
    (fun _ hz => diskRoots_iff_address_zero hh hz)
  intro K hK hprefix
  obtain ⟨N,hN⟩ := hprefix
  exact AdjacentPolynomialBridge.no_roots_of_uniform_prefix hK N hN

/-- The actual full exterior root locus, with its unit-circle boundary,
is connected. No IFS-parameter connectedness theorem is assumed. -/
theorem closedExteriorRoots_connected {h : ℕ} (hh : 1 ≤ h) :
    IsConnected (AntennaRetraction.closedExteriorRoots (h:ℤ)) :=
  exterior_connected_of_disk_connected (diskRoots_connected hh)

/-- A complete actual real core trace now suffices unconditionally for
connectedness of the actual whole-plane nonreal-root closure. -/
theorem core_connected_of_real_trace {h : ℕ} (hh : 1 ≤ h) {a : ℝ} (ha : 1 ≤ a)
    (htrace : ∀ x : ℝ, 1 ≤ |x| → ((x:ℂ) ∈ coreClosure (h:ℤ) ↔ |x| ≤ a)) :
    IsConnected (coreClosure (h:ℤ)) := by
  exact AntennaRetraction.core_connected_of_parameter_locus_and_trace
    (by exact_mod_cast hh) ha htrace (closedExteriorRoots_connected hh)

end ArithmeticTopology.ParameterConnectedness
#print axioms ArithmeticTopology.ParameterConnectedness.diskRoots_connected
#print axioms ArithmeticTopology.ParameterConnectedness.closedExteriorRoots_connected
#print axioms ArithmeticTopology.ParameterConnectedness.core_connected_of_real_trace
