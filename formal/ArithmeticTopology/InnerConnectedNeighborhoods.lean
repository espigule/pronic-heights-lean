import ArithmeticTopology.CylinderIsolation
import ArithmeticTopology.ParameterDisk
import Mathlib.Topology.Connected.LocallyConnected

/-! Connected neighborhoods of the actual parameter locus inside the unit disk. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.InnerConnectedNeighborhoods
open CoefficientAddresses UniformPrefix SeparatedRootPredicate CylinderRootUnion CylinderIsolation

/-- A complete address-zero dictionary provides arbitrarily small connected
relative neighborhoods at every point strictly inside the unit disk. -/
theorem connected_neighborhood {h : ℕ} {S : Set ℂ}
    (hroot : ∀w:ℂ,‖w‖<1 → (w∈S ↔ ∃a:Address h,F h a w=0))
    {z : ℂ} (hzS : z∈S) (hz : ‖z‖<1) {ε : ℝ} (hε : 0<ε) :
    ∃V : Set ℂ, V∈𝓝[S] z ∧ IsConnected V ∧ V⊆S∩ball z ε := by
  classical
  let A := {a : Address h // F h a z=0}
  have ha (a : A) := exists_connected_root_union a.val hz a.property hε
  choose N r hr hrε hunit hconn hmem using ha
  let J : A → Set ℂ := fun a => rootUnion (cylinder (N a) a.val) (closedBall z (r a))
  let V := ⋃a:A,J a
  obtain ⟨a₀,ha₀⟩ := (hroot z hz).mp hzS
  have hzV : z∈V := mem_iUnion.mpr ⟨⟨a₀,ha₀⟩,hmem ⟨a₀,ha₀⟩⟩
  have hVconn : IsConnected V := by
    refine ⟨⟨z,hzV⟩,?_⟩
    exact isPreconnected_iUnion ⟨z,mem_iInter.mpr hmem⟩ (fun a => (hconn a).isPreconnected)
  have hVsub : V⊆S∩ball z ε := by
    intro w hw
    obtain ⟨a,hwK,b,hb,hfb⟩ := mem_iUnion.mp hw
    have hwu : ‖w‖<1 := by simpa using hunit a hwK
    exact ⟨(hroot w hwu).mpr ⟨b,hfb⟩,lt_of_le_of_lt hwK (hrε a)⟩
  have huniform : ∀ᶠw in 𝓝 z,∀a:Address h,F h a w=0 → w∈V := by
    have hu : ∀ᶠw in 𝓝 z,∀a∈(univ:Set (Address h)),F h a w=0 → w∈V := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro a _
      by_cases hfa : F h a z=0
      · let a' : A := ⟨a,hfa⟩
        have haC : a∈cylinder (N a') a := fun _ _ => rfl
        have hCa : cylinder (N a') a∈𝓝 a :=
          (CylinderPrefix.cylinder_isOpen (N a') a).mem_nhds haC
        have heC : ∀ᶠp : ℂ×Address h in 𝓝 (z,a),p.2∈cylinder (N a') a :=
          continuous_snd.continuousAt.eventually hCa
        have heB : ∀ᶠp : ℂ×Address h in 𝓝 (z,a),p.1∈ball z (r a') :=
          continuous_fst.continuousAt.eventually (ball_mem_nhds z (hr a'))
        filter_upwards [heC,heB] with p hpC hpB hfp
        exact mem_iUnion.mpr ⟨a',ball_subset_closedBall hpB,p.2,hpC,hfp⟩
      · have hc : ContinuousAt (fun p : ℂ×Address h => F h p.2 p.1) (z,a) :=
          (F_joint_continuousAt a hz).comp (x := (z,a))
            (f := fun p : ℂ×Address h => (p.2,p.1)) continuous_swap.continuousAt
        filter_upwards [hc.eventually_ne hfa] with p hp hfp
        exact (hp hfp).elim
    simpa only [mem_univ,true_implies] using hu
  have hrel : V∈𝓝[S] z := by
    have hunitn : ∀ᶠw in 𝓝 z,‖w‖<1 := by
      exact (isOpen_lt continuous_norm continuous_const).mem_nhds hz
    apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    refine ⟨{w : ℂ | ‖w‖<1 ∧ ∀a:Address h,F h a w=0 → w∈V},hunitn.and huniform,?_⟩
    rintro w ⟨⟨hwu,hw⟩,hwS⟩
    obtain ⟨a,hfa⟩ := (hroot w hwu).mp hwS
    exact hw a hfa
  exact ⟨V,hrel,hVconn,hVsub⟩

theorem diskRoots_connected_neighborhood {h : ℕ} (hh : 1≤h)
    {z : ℂ} (hzS : z∈ParameterDisk.diskRoots h) (hz : ‖z‖<1)
    {ε : ℝ} (hε : 0<ε) :
    ∃V : Set ℂ,V∈𝓝[ParameterDisk.diskRoots h] z ∧ IsConnected V ∧
      V⊆ParameterDisk.diskRoots h∩ball z ε :=
  connected_neighborhood (fun _ hw => ParameterDisk.diskRoots_iff_address_zero hh hw)
    hzS hz hε

end ArithmeticTopology.InnerConnectedNeighborhoods
#print axioms ArithmeticTopology.InnerConnectedNeighborhoods.connected_neighborhood
#print axioms ArithmeticTopology.InnerConnectedNeighborhoods.diskRoots_connected_neighborhood
