import ArithmeticTopology.HeightTwoPhaseDynamics
import ArithmeticTopology.HeightTwoLimitChecker
import ArithmeticTopology.HeightTwoCubicTrace
import ArithmeticTopology.HeightTwoEndpointInactive

/-! The positive Tribonacci parameter, with its exact rational bracket and
an unconditional upper bound for the actual height-two real core. -/
noncomputable section
open Set
namespace ArithmeticTopology.TribonacciParameter
open HeightTwoPhaseDynamics HeightTwoLimitChecker

private theorem exists_parameter :
    ∃ r : ℝ, (rhoLo:ℝ) ≤ r ∧ r ≤ (rhoHi:ℝ) ∧ cubic r = 0 := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc
    (show (rhoLo:ℝ) ≤ (rhoHi:ℝ) by norm_num [rhoLo,rhoHi])
    (show ContinuousOn cubic (Icc (rhoLo:ℝ) (rhoHi:ℝ)) by unfold cubic; fun_prop)
    (show (0:ℝ) ∈ Icc (cubic rhoLo) (cubic rhoHi) by
      constructor <;> norm_num [cubic,rhoLo,rhoHi])
  exact ⟨r,hr.1,hr.2,he⟩

def rho : ℝ := Classical.choose exists_parameter

theorem rho_spec : (rhoLo:ℝ) ≤ rho ∧ rho ≤ (rhoHi:ℝ) ∧ cubic rho = 0 :=
  Classical.choose_spec exists_parameter

theorem rho_bounds : (433:ℝ)/250 < rho ∧ rho < 4598217/2500000 ∧ 1 < rho ∧ rho < 2 := by
  obtain ⟨hl,hu,_⟩ := rho_spec
  norm_num [rhoLo,rhoHi] at hl hu
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

private theorem cubic_strictMono : StrictMonoOn cubic (Ici (1:ℝ)) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 < y := lt_of_le_of_lt hx1 hxy
  have ha : 0 ≤ x^2-x := by nlinarith
  have hb : 0 < y^2-y := by nlinarith
  have hc : 1 ≤ x*y := by nlinarith
  have hp : 0 < (y-x)*(x^2+x*y+y^2-x-y-1) :=
    mul_pos (by linarith) (by linarith)
  unfold cubic
  nlinarith [hp]

theorem cubic_nonpos_iff {x : ℝ} (hx : 1 ≤ x) : cubic x ≤ 0 ↔ x ≤ rho := by
  have hr : 1 ≤ rho := rho_bounds.2.2.1.le
  have hz := rho_spec.2.2
  constructor
  · intro hc
    by_contra hn
    have := cubic_strictMono hr hx (lt_of_not_ge hn)
    linarith
  · intro hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact hz.le
    · have := cubic_strictMono hx hr hlt
      linarith

/-- The isolated double-zero endpoint is inactive, so the cubic upper bound
has no exceptional actual-core point. -/
theorem real_core_abs_le {x : ℝ} (hx : (x:ℂ) ∈ coreClosure 2) : |x| ≤ rho := by
  by_cases hl : 1 ≤ |x|
  · apply (cubic_nonpos_iff hl).mp
    rcases HeightTwoCubicTrace.real_core_cubic_nonpos_or_endpoint hx with hc | he
    · exact hc
    · exfalso
      apply HeightTwoEndpointInactive.two_not_mem_core
      rcases le_total 0 x with hp | hn
      · rw [abs_of_nonneg hp] at he
        simpa [he] using hx
      · have hm := RootSymmetry.core_neg_mem hx
        rw [abs_of_nonpos hn] at he
        simpa only [← Complex.ofReal_neg,he] using hm
  · exact le_trans (le_of_lt (lt_of_not_ge hl)) rho_bounds.2.2.1.le

end ArithmeticTopology.TribonacciParameter
#print axioms ArithmeticTopology.TribonacciParameter.rho_spec
#print axioms ArithmeticTopology.TribonacciParameter.rho_bounds
#print axioms ArithmeticTopology.TribonacciParameter.cubic_nonpos_iff
#print axioms ArithmeticTopology.TribonacciParameter.real_core_abs_le
