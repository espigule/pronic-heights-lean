import ArithmeticTopology.FiniteJetPerturbation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter Set
open scoped Topology
namespace ArithmeticTopology.CuspSmallScale

/-- The logarithmic loss is dominated by the vanishing endpoint distance. -/
theorem budget (η:ℝ) (hη:0<η) : ∃δ0:ℝ, 0<δ0 ∧ ∀δ:ℝ,
    0<δ→δ<δ0→δ*(1+Real.log (1/δ))<η := by
  have hi : Tendsto (fun δ:ℝ=>δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun δ:ℝ=>Real.log δ*δ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1)
  have ht : Tendsto (fun δ:ℝ=>δ*(1+Real.log (1/δ))) (𝓝[>] 0) (𝓝 0) := by
    have hh := hi.sub hl
    simp only [sub_zero] at hh
    convert hh using 1
    funext δ
    rw [one_div,Real.log_inv]
    ring
  have hev := ht.eventually (eventually_lt_nhds hη)
  obtain ⟨δ0,hδ0,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨δ0,hδ0,fun δ hd hd0=>hsub ⟨hd,hd0⟩⟩

theorem small_constant {K γ:ℝ} (hK:0<K) (hγ:0<γ) :
    ∃κ:ℝ,0<κ ∧ κ≤1 ∧ K*κ^2<γ := by
  let κ := min 1 (γ/(2*K))
  have hk : 0<κ := lt_min zero_lt_one (by positivity)
  have hk1 : κ≤1 := min_le_left _ _
  have hkγ : κ≤γ/(2*K) := min_le_right _ _
  have hprod : κ*(2*K)≤γ := (le_div_iff₀ (by positivity : 0<2*K)).mp hkγ
  have hsq : κ^2≤κ := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq hK.le
  exact ⟨κ,hk,hk1,by nlinarith⟩

/-- The proposed cusp width gives its exact squared perturbation budget. -/
theorem width_square {δ κ y:ℝ} (hd:0<δ) (hd1:δ≤1) (hk:0≤κ)
    (hy:|y|≤κ*Real.sqrt (δ/(1+Real.log (1/δ)))) :
    y^2≤κ^2*δ/(1+Real.log (1/δ)) := by
  have hlog : 0≤Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hd1))
  have hden : 0<1+Real.log (1/δ) := by linarith
  have hsq := Real.sq_sqrt (show 0≤δ/(1+Real.log (1/δ)) by positivity)
  have he := (sq_le_sq₀ (abs_nonneg y) (mul_nonneg hk (Real.sqrt_nonneg _))).mpr hy
  rw [sq_abs,mul_pow,hsq] at he
  simpa only [mul_div_assoc] using he

end ArithmeticTopology.CuspSmallScale
#print axioms ArithmeticTopology.CuspSmallScale.budget
#print axioms ArithmeticTopology.CuspSmallScale.small_constant
#print axioms ArithmeticTopology.CuspSmallScale.width_square
