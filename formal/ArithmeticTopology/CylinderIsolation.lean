import ArithmeticTopology.CylinderRootUnion

/-! Actual connected root neighborhoods from isolated analytic zeros. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.CylinderIsolation
open CoefficientAddresses UniformPrefix SeparatedRootPredicate CylinderRootUnion

theorem exists_unique_root_ball {h : ℕ} (a : Address h) {z : ℂ}
    (hz : ‖z‖<1) {ε : ℝ} (hε : 0<ε) :
    ∃r>0,r<ε ∧ closedBall z r⊆ball 0 1 ∧
      ∀w∈closedBall z r,F h a w=0 → w=z := by
  have hf := RootSeries.integerDigitFunction_differentiableOn (digits h a) (digits_bound h a)
  have hf0 : F h a 0≠0 := by simp [F,RootSeries.integerDigitFunction_zero]
  have hzU : z∈ball (0:ℂ) 1 := by simpa using hz
  have ha := hf.analyticOnNhd isOpen_ball
  have hne : ∀ᶠw in 𝓝[≠] z,F h a w≠0 := by
    rcases (ha z hzU).eventually_eq_zero_or_eventually_ne_zero with he | hn
    · have hzero := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0:ℂ) 1).isPreconnected hzU he
      exact False.elim (hf0 (hzero (by simp : (0:ℂ)∈ball (0:ℂ) 1)))
    · exact hn
  have hpunct : ∀ᶠw in 𝓝 z,w≠z → F h a w≠0 := by
    simpa using eventually_nhdsWithin_iff.mp hne
  have hunit : ∀ᶠw in 𝓝 z,w∈ball (0:ℂ) 1 := isOpen_ball.mem_nhds hzU
  obtain ⟨η,hη,hlocal⟩ := Metric.eventually_nhds_iff.mp (hpunct.and hunit)
  let r := min (η/2) (ε/2)
  have hr : 0<r := lt_min (half_pos hη) (half_pos hε)
  have hrη : r<η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη)
  refine ⟨r,hr,lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε),?_,?_⟩
  · intro w hw
    exact (hlocal (lt_of_le_of_lt hw hrη)).2
  · intro w hw hfw
    by_contra hwz
    exact (hlocal (lt_of_le_of_lt hw hrη)).1 hwz hfw

/-- Every actual address zero has an arbitrarily small connected compact
root union over an open coefficient cylinder containing that address. -/
theorem exists_connected_root_union {h : ℕ} (a : Address h) {z : ℂ}
    (hz : ‖z‖<1) (hfz : F h a z=0) {ε : ℝ} (hε : 0<ε) :
    ∃N:ℕ,∃r>0,r<ε ∧ closedBall z r⊆ball 0 1 ∧
      IsConnected (rootUnion (cylinder N a) (closedBall z r)) ∧
      z∈rootUnion (cylinder N a) (closedBall z r) := by
  obtain ⟨r,hr,hrε,hunit,hunique⟩ := exists_unique_root_ball a hz hε
  have hsunit : ∀w∈sphere z r,‖w‖<1 := fun w hw => by
    simpa using hunit (sphere_subset_closedBall hw)
  have hno : a∉hasRootIn h (sphere z r) := by
    rintro ⟨w,hw,hfw⟩
    exact ne_of_mem_sphere hw hr.ne' (hunique w (sphere_subset_closedBall hw) hfw)
  obtain ⟨N,hN⟩ := CylinderPrefix.open_contains_cylinder
    (hasRootIn_isClosed (isCompact_sphere z r) hsunit).isOpen_compl hno
  have hinside : ∀b∈cylinder N a,∀w∈closedBall z r,F h b w=0 →
      w∈interior (closedBall z r) := by
    intro b hb w hw hfw
    have hws : w∉sphere z r := fun hh => hN hb ⟨w,hh,hfw⟩
    have hwb : w∈ball z r := lt_of_le_of_ne hw (by simpa only [mem_sphere] using hws)
    exact isOpen_ball.subset_interior_iff.mpr ball_subset_closedBall hwb
  refine ⟨N,r,hr,hrε,hunit,?_,?_⟩
  · exact cylinder_rootUnion_connected N a (isCompact_closedBall z r)
      (fun w hw => by simpa using hunit hw) hinside (mem_closedBall_self hr.le) hfz hunique
  · exact ⟨mem_closedBall_self hr.le,a,(fun _ _ => rfl),hfz⟩

end ArithmeticTopology.CylinderIsolation
#print axioms ArithmeticTopology.CylinderIsolation.exists_unique_root_ball
#print axioms ArithmeticTopology.CylinderIsolation.exists_connected_root_union
