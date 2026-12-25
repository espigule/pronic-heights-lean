import ArithmeticTopology.PerturbationScaling
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Uniform geometric rescaling of a locally factored analytic function.
No zero-persistence or arithmetic conclusion is a hypothesis. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.AnalyticRescaling

/-- Every fixed rescaled disk eventually maps inside any neighborhood of the
center under a shrinking affine map. -/
theorem affine_disks_eventually_within {c : ℂ} {U : Set ℂ} (hU : U ∈ 𝓝 c)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ w ∈ closedBall (0 : ℂ) R, c+a n*w ∈ U := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hU
  have hs : Tendsto (fun n => ‖a n‖*(|R|+1)) atTop (𝓝 0) := by
    simpa using ha.norm.mul_const (|R|+1)
  filter_upwards [hs.eventually (eventually_lt_nhds hδ)] with n hn w hw
  apply hball
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul]
  have hwR : ‖w‖ ≤ R := by simpa using hw
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by linarith [le_abs_self R] : ‖w‖ ≤ |R|+1) (norm_nonneg _)) hn

/-- Multiplication by a fixed monomial preserves uniform convergence of the
continuous factor on any fixed rescaled disk. -/
theorem monomial_times_rescaled_factor_tendstoUniformlyOn
    {g : ℂ → ℂ} {c : ℂ} (hg : ContinuousAt g c)
    {a : ℕ → ℂ} (ha : Tendsto a atTop (𝓝 0)) (ν : ℕ) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => fun w : ℂ => w^ν*g (c+a n*w))
      (fun w => w^ν*g c) atTop (closedBall 0 R) := by
  have hgu := PerturbationScaling.continuous_rescaling_tendstoUniformlyOn hg ha R
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let B : ℝ := (|R|+1)^ν
  have hB : 0 < B := by dsimp [B]; positivity
  have he := Metric.tendstoUniformlyOn_iff.mp hgu (ε/B) (div_pos hε hB)
  filter_upwards [he] with n hn w hw
  have hgw := hn w hw
  have hwR : ‖w‖ ≤ |R|+1 := by
    have hw' : ‖w‖ ≤ R := by simpa using hw
    linarith [le_abs_self R]
  have hwp : ‖w^ν‖ ≤ B := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg w) hwR ν
  rw [dist_eq_norm, ← mul_sub, norm_mul]
  rw [dist_eq_norm] at hgw
  calc
    ‖w^ν‖*‖g c-g (c+a n*w)‖ ≤ B*‖g c-g (c+a n*w)‖ :=
      mul_le_mul_of_nonneg_right hwp (norm_nonneg _)
    _ < B*(ε/B) := mul_lt_mul_of_pos_left hgw hB
    _ = ε := by field_simp

/-- Factoring the zero cancels the growing normalizing power exactly. -/
theorem factored_geometric_rescaling_tendstoUniformlyOn
    {f g : ℂ → ℂ} {r q : ℝ} {ν : ℕ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (hpow : q^ν = r)
    (hg : ContinuousAt g (r : ℂ))
    (hfactor : ∀ᶠ z in 𝓝 (r : ℂ), f z = (z-(r : ℂ))^ν*g z) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => fun w : ℂ =>
      (((r : ℂ)^n)⁻¹)*f ((r : ℂ)+(q : ℂ)^n*w))
      (fun w => w^ν*g (r : ℂ)) atTop (closedBall 0 R) := by
  have hqnorm : ‖(q : ℂ)‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hlim : Tendsto (fun n : ℕ => (q : ℂ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqnorm
  have hbase := monomial_times_rescaled_factor_tendstoUniformlyOn hg hlim ν R
  have hevent := affine_disks_eventually_within hfactor hlim R
  apply hbase.congr
  filter_upwards [hevent] with n hn w hw
  dsimp only
  rw [hn w hw, add_sub_cancel_left, mul_pow]
  have hp : ((q : ℂ)^n)^ν = (r : ℂ)^n := by
    rw [← pow_mul, Nat.mul_comm n ν, pow_mul]
    congr 1
    exact_mod_cast hpow
  rw [hp]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp [hr0]
  ring

/-- A genuine analytic double zero of a function nonzero at the disk center
has finite order at least two and an analytic nonvanishing local factor. -/
theorem analytic_double_zero_factor {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0)
    {c : ℂ} (hc : ‖c‖ < 1) (hzero : f c = 0) (hder : HasDerivAt f 0 c) :
    ∃ ν : ℕ, 2 ≤ ν ∧ ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
      ∀ᶠ z in 𝓝 c, f z = (z-c)^ν*g z := by
  have ha := hf.analyticOnNhd isOpen_ball
  have hcU : c ∈ ball (0 : ℂ) 1 := by simpa using hc
  have hnot : ¬ ∀ᶠ z in 𝓝 c, f z = 0 := by
    intro he
    have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hcU he
    exact hf0 (hall (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1))
  obtain ⟨ν,g,hg,hg0,hfactor⟩ :=
    (ha c hcU).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnot
  simp only [smul_eq_mul] at hfactor
  have hν0 : ν ≠ 0 := by
    intro he
    subst ν
    have hv := hfactor.self_of_nhds
    simp only [pow_zero,one_mul,hzero] at hv
    exact hg0 hv.symm
  have hν1 : ν ≠ 1 := by
    intro he
    subst ν
    have hgder := hg.differentiableAt.hasDerivAt
    have hp := ((hasDerivAt_id c).sub_const c).mul hgder
    have hp' : HasDerivAt (fun z => (z-c)*g z) (g c) c := by simpa using hp
    have heq : f =ᶠ[𝓝 c] (fun z => (z-c)*g z) := by simpa using hfactor
    have hfd := hp'.congr_of_eventuallyEq heq
    exact hg0 (hfd.unique hder)
  exact ⟨ν,by omega,g,hg,hg0,hfactor⟩

/-- Exact normalization of the shrinking perturbing monomial. -/
theorem normalized_geometric_monomials_tendstoUniformlyOn {r q : ℝ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => fun w : ℂ =>
      ((r : ℂ)^n)⁻¹*((r : ℂ)+(q : ℂ)^n*w)^n)
      (fun _ => 1) atTop (closedBall 0 R) := by
  have hb := PerturbationScaling.geometric_scaled_monomials_tendstoUniformlyOn
    (r⁻¹) R hq0 hq1
  apply hb.congr
  filter_upwards [] with n w _hw
  dsimp only
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : (1+(((r⁻¹*q^n : ℝ) : ℂ))*w) =
      (r : ℂ)⁻¹*((r : ℂ)+(q : ℂ)^n*w) := by
    push_cast
    field_simp [hr0]
  rw [he, mul_pow, inv_pow]

/-- Full uniform limit of the rescaled perturbed function on fixed disks.
The local analytic factor, and the relation q^ν=r, cancel the normalization. -/
theorem perturbed_geometric_rescaling_tendstoUniformlyOn
    {f g : ℂ → ℂ} {r q : ℝ} {ν : ℕ}
    (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (hpow : q^ν = r)
    (hg : ContinuousAt g (r : ℂ))
    (hfactor : ∀ᶠ z in 𝓝 (r : ℂ), f z = (z-(r : ℂ))^ν*g z)
    (ε : ℂ) (R : ℝ) :
    TendstoUniformlyOn (fun n : ℕ => fun w : ℂ =>
      ((r : ℂ)^n)⁻¹*(f ((r : ℂ)+(q : ℂ)^n*w)+ε*((r : ℂ)+(q : ℂ)^n*w)^n))
      (fun w => w^ν*g (r : ℂ)+ε) atTop (closedBall 0 R) := by
  have hf := factored_geometric_rescaling_tendstoUniformlyOn hr hq0 hq1 hpow hg hfactor R
  have hm := normalized_geometric_monomials_tendstoUniformlyOn hr hq0 hq1 R
  have he := (uniformContinuous_const_smul ε).comp_tendstoUniformlyOn hm
  have hh : TendstoUniformlyOn (fun n : ℕ => fun w : ℂ =>
      ((r : ℂ)^n)⁻¹*f ((r : ℂ)+(q : ℂ)^n*w)+
        ε*(((r : ℂ)^n)⁻¹*((r : ℂ)+(q : ℂ)^n*w)^n))
      (fun w => w^ν*g (r : ℂ)+ε) atTop (closedBall 0 R) := by
    simpa only [Pi.add_def, Function.comp_def, smul_eq_mul, mul_one] using hf.add he
  apply hh.congr
  filter_upwards [] with n w _hw
  dsimp only
  ring

end ArithmeticTopology.AnalyticRescaling

#print axioms ArithmeticTopology.AnalyticRescaling.affine_disks_eventually_within
#print axioms ArithmeticTopology.AnalyticRescaling.monomial_times_rescaled_factor_tendstoUniformlyOn
#print axioms ArithmeticTopology.AnalyticRescaling.factored_geometric_rescaling_tendstoUniformlyOn
#print axioms ArithmeticTopology.AnalyticRescaling.analytic_double_zero_factor
#print axioms ArithmeticTopology.AnalyticRescaling.normalized_geometric_monomials_tendstoUniformlyOn
#print axioms ArithmeticTopology.AnalyticRescaling.perturbed_geometric_rescaling_tendstoUniformlyOn
