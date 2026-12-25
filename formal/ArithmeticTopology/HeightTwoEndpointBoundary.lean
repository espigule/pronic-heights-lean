import ArithmeticTopology.TribonacciParameter

noncomputable section
open Set
namespace ArithmeticTopology.HeightTwoEndpointBoundary
open TribonacciParameter

/-- The right endpoint is not a planar interior point of the actual core. -/
theorem rho_not_interior : (rho:ℂ)∉interior (coreClosure 2) := by
  intro hc
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have hx : ((rho+ε/2:ℝ):ℂ)∈Metric.ball (rho:ℂ) ε := by
    rw [Metric.mem_ball,Complex.isometry_ofReal.dist_eq,Real.dist_eq]
    have he : rho+ε/2-rho=ε/2 := by ring
    rw [he,abs_of_pos (by positivity)]
    linarith
  have hbound := real_core_abs_le (hball hx)
  have hr : 0<rho := lt_trans (by norm_num) rho_bounds.2.2.1
  rw [abs_of_pos (by positivity : 0<rho+ε/2)] at hbound
  linarith

end ArithmeticTopology.HeightTwoEndpointBoundary
#print axioms ArithmeticTopology.HeightTwoEndpointBoundary.rho_not_interior
