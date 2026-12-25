import ArithmeticTopology.ProperUniformModel
import ArithmeticTopology.BentGraphSeparatorGeometry
import ArithmeticTopology.CoreRadialBound

/-! The physical geometry and unbounded radial end of the uniform proper
separator. Finite guard exclusions remain separate arithmetic statements. -/
noncomputable section
open Set
namespace ArithmeticTopology.ProperUniformGeometry
open ProperUniformModel

theorem connector_order {p : ℝ} (hp : 5≤p) : 1/2+1/(4*p)<kappa p := by
  have hp0 : 0<p := by linarith
  have hpn : p≠0 := ne_of_gt hp0
  have he : (kappa p-(1/2+1/(4*p)))*(8*p^3)=3*p^2*(p-5)+14*p-15 := by
    unfold kappa
    field_simp
    ring
  have hs : 0≤3*p^2*(p-5) := mul_nonneg (by positivity) (sub_nonneg.mpr hp)
  have hd : 0<8*p^3 := by positivity
  nlinarith

theorem kappa_bounds {p : ℝ} (hp : 5≤p) : 0<kappa p ∧ kappa p<1 := by
  have hp0 : 0<p := by linarith
  have hpn : p≠0 := ne_of_gt hp0
  have hc := connector_order hp
  have hf : 0<1/(4*p) := by positivity
  constructor
  · linarith
  · have he : (1-kappa p)*(8*p^3)=p^3+13*p*(p-2)+12*p+15 := by
      unfold kappa
      field_simp
      ring
    have hs : 0<13*p*(p-2) := mul_pos (by positivity) (by linarith)
    have hd : 0<8*p^3 := by positivity
    have hpc : 0<p^3 := by positivity
    nlinarith

theorem graphs_continuous (p : ℝ) :
    Continuous (lowerGraph p) ∧ Continuous (upperGraph p) := by
  unfold lowerGraph upperGraph
  constructor <;> fun_prop

theorem graphs_order {p : ℝ} (hp : 5≤p) {T : ℝ} (hT : T≤joinHeight p) :
    lowerGraph p T<upperGraph p T := by
  have hp0 : 0<p := by linarith
  have hpn : p≠0 := ne_of_gt hp0
  have hps : 0<p^2 := by positivity
  have ht : T*p^2≤1 := (le_div_iff₀ hps).mp hT
  have hc := connector_order hp
  have he : (upperGraph p T-lowerGraph p T)*p^3=kappa p-T*p^2/2-1/(4*p) := by
    unfold upperGraph lowerGraph
    field_simp
    ring
  have hpc : 0<p^3 := by positivity
  nlinarith

theorem lowerGraph_gt_one {p T : ℝ} (hp : 5≤p) (hT : 0≤T) :
    1<lowerGraph p T := by
  have hp0 : 0<p := by linarith
  have hdiv : 1/(2*p)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha : 0≤3*T/(2*p) := by positivity
  have hb : 0<1/(4*p^4) := by positivity
  unfold lowerGraph
  linarith

theorem upperGraph_gt_one {p T : ℝ} (hp : 5≤p) (hT : 0≤T) :
    1<upperGraph p T := by
  have hp0 : 0<p := by linarith
  have hdiv : 1/(2*p)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ha : 0≤T/p := div_nonneg hT hp0.le
  have hb : 0<kappa p/p^3 := div_pos (kappa_bounds hp).1 (by positivity)
  unfold upperGraph
  linarith

theorem lower_chart {p : ℝ} (hp : p≠0) (w : ℝ) :
    lowerGraph p (w/p^2)=chartX p (3*w/2+1/(4*p)) := by
  unfold lowerGraph chartX
  field_simp
  ring

theorem connector_chart {p : ℝ} (hp : p≠0) (t : ℝ) :
    (1-t)*lowerGraph p (joinHeight p)+t*upperGraph p (joinHeight p)=
      chartX p (3/2+1/(4*p)+(kappa p-1/2-1/(4*p))*t) := by
  unfold lowerGraph upperGraph joinHeight chartX
  field_simp
  ring

/-- The entire unbounded F end is excluded from the actual core, including
any real contact, by the sharp actual radial support bound. -/
theorem upper_tail_not_mem_core {h : ℕ} (hh : 1≤h) {p : ℝ} (hp : 5≤p)
    (hheight : (h : ℝ)≤Q p) {z : ℂ} (hT : p/2≤z.im^2)
    (hx : z.re=upperGraph p (z.im^2)) : z∉coreClosure (h : ℤ) := by
  have hp0 : 0<p := by linarith
  have hpn : p≠0 := ne_of_gt hp0
  have hk := (kappa_bounds hp).1
  have hxp : p+(z.im^2-1/2)/p≤z.re := by
    rw [hx]
    unfold upperGraph
    have hh : 0≤kappa p/p^3 := div_nonneg hk.le (by positivity)
    have he : p-1/(2*p)+z.im^2/p=p+(z.im^2-1/2)/p := by field_simp; ring
    linarith
  have hbase : 0≤p+(z.im^2-1/2)/p := by
    have hz : 0≤(z.im^2-1/2)/p := div_nonneg (by linarith) hp0.le
    linarith
  have hsquare : (p+(z.im^2-1/2)/p)^2≤z.re^2 := sq_le_sq₀ hbase (hbase.trans hxp) |>.mpr hxp
  have hid : (p+(z.im^2-1/2)/p)^2=p^2+2*z.im^2-1+((z.im^2-1/2)/p)^2 := by
    field_simp
    ring
  have hnorm : ‖z‖^2=z.re^2+z.im^2 := by rw [Complex.sq_norm]; simp [Complex.normSq_apply, pow_two]
  have hb : (p+1/2)^2<‖z‖^2 := by nlinarith [sq_nonneg ((z.im^2-1/2)/p)]
  have hnormgt : p+1/2<‖z‖ := by nlinarith [norm_nonneg z]
  have hsq : (Real.sqrt (h : ℝ))^2=(h : ℝ) := Real.sq_sqrt (Nat.cast_nonneg h)
  have hsqrt : Real.sqrt (h : ℝ)<p-1/2 := by
    unfold Q at hheight
    nlinarith [Real.sqrt_nonneg (h : ℝ)]
  exact CoreRadialBound.not_mem_core_of_radial_bound hh (by linarith)

/-- The physical A, connector B and C--F boundary families, once excluded,
separate any actual core point to the right of the upper graph from the unit
circle point1. All topology and placement of the central witness are proved. -/
theorem separator_of_parts {h : ℤ} (hh : 1≤h) {p : ℝ} (hp : 5≤p)
    (hA : ∀ z : ℂ, z.im^2≤joinHeight p → z.re=lowerGraph p (z.im^2) → z∉coreClosure h)
    (hB : ∀ z : ℂ, z.im^2=joinHeight p → lowerGraph p (joinHeight p)≤z.re →
      z.re≤upperGraph p (joinHeight p) → z∉coreClosure h)
    (hC : ∀ z : ℂ, joinHeight p≤z.im^2 → z.re=upperGraph p (z.im^2) → z∉coreClosure h)
    {x : ℂ} (hx : x∈coreClosure h) (hxr : upperGraph p (x.im^2)<x.re) :
    Classification.HasCoreSeparator h := by
  have hc := graphs_continuous p
  apply BentGraphSeparatorGeometry.separator_of_three_parts hc.1 hc.2
    (fun t ht => (graphs_order hp ht.2).le) hA hB hC hx (Or.inr hxr)
    (y:=1) (GeometricInputs.unit_circle_subset_coreClosure hh (by simp))
  intro hU
  rcases hU with ha|hb
  · have hs : lowerGraph p 0<1 := by simpa using ha.2
    linarith [lowerGraph_gt_one hp (T:=0) le_rfl]
  · have hs : upperGraph p 0<1 := by simpa using hb
    linarith [upperGraph_gt_one hp (T:=0) le_rfl]

end ArithmeticTopology.ProperUniformGeometry
#print axioms ArithmeticTopology.ProperUniformGeometry.connector_order
#print axioms ArithmeticTopology.ProperUniformGeometry.kappa_bounds
#print axioms ArithmeticTopology.ProperUniformGeometry.graphs_continuous
#print axioms ArithmeticTopology.ProperUniformGeometry.graphs_order
#print axioms ArithmeticTopology.ProperUniformGeometry.lowerGraph_gt_one
#print axioms ArithmeticTopology.ProperUniformGeometry.upperGraph_gt_one
#print axioms ArithmeticTopology.ProperUniformGeometry.lower_chart
#print axioms ArithmeticTopology.ProperUniformGeometry.connector_chart
#print axioms ArithmeticTopology.ProperUniformGeometry.upper_tail_not_mem_core
#print axioms ArithmeticTopology.ProperUniformGeometry.separator_of_parts
