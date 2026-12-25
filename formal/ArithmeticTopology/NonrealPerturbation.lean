import ArithmeticTopology.AnalyticRescaling
import ArithmeticTopology.LimitPolynomialRoots

/-! Actual nonreal zeros of high-degree monomial perturbations of a double
zero. The uniform rescaling and local analytic zero stability are both proved. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.NonrealPerturbation

/-- A fixed unit sign produces nonreal perturbed zeros arbitrarily near any
real double zero of a normalized analytic function in the unit disk. -/
theorem exists_sign_eventually_nonreal_zeros {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hz : f (r : ℂ) = 0) (hd : HasDerivAt f 0 (r : ℂ)) :
    ∃ ε : ℤ, (ε=1 ∨ ε=-1) ∧ ∀ δ : ℝ, 0 < δ →
      ∀ᶠ N in atTop, ∃ z : ℂ, ‖z‖ < 1 ∧ z.im ≠ 0 ∧
        dist z (r : ℂ) < δ ∧ f z+(ε : ℂ)*z^N = 0 := by
  have hrnorm : ‖(r : ℂ)‖ < 1 := by
    simpa [Real.norm_eq_abs,abs_of_pos hr0] using hr1
  obtain ⟨ν,hν,g,hg,hg0,hfactor⟩ :=
    AnalyticRescaling.analytic_double_zero_factor hf hf0 hrnorm hz hd
  obtain ⟨ε,hε,w₀,hw₀,hroot⟩ := LimitPolynomialRoots.exists_good_sign hg0 hν
  refine ⟨ε,hε,?_⟩
  intro δ hδ
  let p : ℂ → ℂ := fun w => w^ν*g (r : ℂ)+(ε : ℂ)
  have hp : Differentiable ℂ p := by dsimp [p]; fun_prop
  have hp0 : p 0 ≠ 0 := by
    dsimp [p]
    rw [zero_pow (by omega : ν ≠ 0),zero_mul,zero_add]
    rcases hε with rfl | rfl <;> norm_num
  have hpr : p w₀ = 0 := by dsimp [p]; simpa [mul_comm] using hroot
  obtain ⟨ρ,hρ,_hρ1,hnonreal,hboundary⟩ :=
    LimitPolynomialRoots.entire_nonreal_isolating_disk hp hp0 hw₀ (by norm_num : (0 : ℝ)<1)
  obtain ⟨η,hη,hstable⟩ := RootSeries.uniform_zero_stability hρ hp.continuous.continuousOn hpr hboundary
  let q : ℝ := r^((ν : ℝ)⁻¹)
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr0 _
  have hq1 : q < 1 := Real.rpow_lt_one hr0.le hr1 (by positivity : 0 < (ν : ℝ)⁻¹)
  have hqpow : q^ν = r := Real.rpow_inv_natCast_pow hr0.le (by omega)
  let R : ℝ := ‖w₀‖+ρ
  have hsub : closedBall w₀ ρ ⊆ closedBall (0 : ℂ) R := by
    intro w hw
    simpa only [mem_closedBall,dist_zero_right] using norm_le_of_mem_closedBall hw
  let G : ℕ → ℂ → ℂ := fun N w =>
    ((r : ℂ)^N)⁻¹*(f ((r : ℂ)+(q : ℂ)^N*w)+(ε : ℂ)*((r : ℂ)+(q : ℂ)^N*w)^N)
  have hGU : TendstoUniformlyOn G p atTop (closedBall 0 R) :=
    AnalyticRescaling.perturbed_geometric_rescaling_tendstoUniformlyOn
      hr0 hq0.le hq1 hqpow hg.continuousAt hfactor (ε : ℂ) R
  have hclose := Metric.tendstoUniformlyOn_iff.mp hGU η hη
  have hqnorm : ‖(q : ℂ)‖ < 1 := by
    simpa [Real.norm_eq_abs,abs_of_pos hq0] using hq1
  have hlim : Tendsto (fun N : ℕ => (q : ℂ)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm
  have hU : ball (0 : ℂ) 1 ∩ ball (r : ℂ) δ ∈ 𝓝 (r : ℂ) :=
    inter_mem (isOpen_ball.mem_nhds (by simpa using hrnorm)) (ball_mem_nhds _ hδ)
  have hmap := AnalyticRescaling.affine_disks_eventually_within hU hlim R
  filter_upwards [hclose,hmap] with N hN hmapN
  have hdiff : DiffContOnCl ℂ (G N) (ball w₀ ρ) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    have hwC : w ∈ closedBall w₀ ρ := by rwa [closure_ball _ hρ.ne'] at hw
    have hfarg : DifferentiableAt ℂ f ((r : ℂ)+(q : ℂ)^N*w) :=
      hf.differentiableAt (isOpen_ball.mem_nhds (hmapN w (hsub hwC)).1)
    have haff : DifferentiableAt ℂ (fun z => (r : ℂ)+(q : ℂ)^N*z) w := by fun_prop
    exact (((hfarg.comp w haff).add ((haff.pow N).const_mul (ε : ℂ))).const_mul
      (((r : ℂ)^N)⁻¹)).differentiableWithinAt
  obtain ⟨w,hw,hGw⟩ := hstable (G N) hdiff (fun w hw => by
    simpa only [dist_eq_norm,norm_sub_rev] using hN w (hsub hw))
  have hwC : w ∈ closedBall w₀ ρ := ball_subset_closedBall hw
  refine ⟨(r : ℂ)+(q : ℂ)^N*w,?_,?_,(hmapN w (hsub hwC)).2,?_⟩
  · simpa only [mem_ball,dist_zero_right] using (hmapN w (hsub hwC)).1
  · rw [← Complex.ofReal_pow]
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      zero_mul,zero_add,add_zero]
    exact mul_ne_zero (pow_ne_zero N hq0.ne') (hnonreal w hwC)
  · have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    exact (mul_eq_zero.mp hGw).resolve_left (inv_ne_zero (pow_ne_zero N hrC))

end ArithmeticTopology.NonrealPerturbation

#print axioms ArithmeticTopology.NonrealPerturbation.exists_sign_eventually_nonreal_zeros
