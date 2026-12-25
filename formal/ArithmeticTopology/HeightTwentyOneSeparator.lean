import ArithmeticTopology.CorePrefixExclusion
import ArithmeticTopology.Classification
import Mathlib.Tactic.LinearCombination

/-! A complete actual-core vertical barrier at height 21. -/

noncomputable section
open Set
namespace ArithmeticTopology.HeightTwentyOneSeparator
open FinitePrefixExclusion SupportCoordinateBounds CorePrefixExclusion

/-- Every digit exits the support rectangle after one step on this line. -/
theorem vertical_escape {c : ℂ} (hx : c.re = 67/13) :
    CorePrefixExclusion.Escapes 21 c 1 (2*c.re,1) := by
  right
  intro d
  change Exit 21 c (step c d.val (2*c.re,1))
  by_cases hd : d.val ≤ 9
  · left
    have hdr : (d.val : ℝ) ≤ 9 := by exact_mod_cast hd
    have ha := le_abs_self (2*c.re-(d.val : ℝ))
    dsimp [step]
    rw [hx] at *
    norm_num at *
    nlinarith
  · right
    have hdr : (10 : ℝ) ≤ d.val := by exact_mod_cast (show (10 : ℤ) ≤ d.val by omega)
    have ha := neg_le_abs (2*c.re*(2*c.re-(d.val : ℝ))-(c.re^2+c.im^2))
    dsimp [step]
    rw [hx] at *
    norm_num at *
    nlinarith [sq_nonneg c.im]

/-- The entire line, including its real point, misses the actual global core. -/
theorem vertical_not_mem_core {c : ℂ} (hx : c.re = 67/13) :
    c ∉ coreClosure 21 := by
  apply escapes_not_mem_core (by norm_num : 1 ≤ (21 : ℕ))
  · rw [hx]
    norm_num
  · exact vertical_escape hx

def witness : ℂ := ⟨11/2, Real.sqrt 3/2⟩

theorem witness_re : witness.re = 11/2 := rfl

theorem witness_im_ne_zero : witness.im ≠ 0 := by
  dsimp [witness]
  positivity

theorem witness_norm_gt_one : 1 < ‖witness‖ := by
  have hr := Complex.re_le_norm witness
  rw [witness_re] at hr
  linarith

theorem witness_quadratic : witness^2-11*witness+31 = 0 := by
  apply Complex.ext <;> norm_num [witness, pow_two, Complex.mul_re, Complex.mul_im]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · ring

/-- The outer witness is realized by the bounded address 10,-21,-21,... . -/
theorem witness_mem_rootClosure : witness ∈ rootClosure 21 := by
  apply (Annulus.exterior_rootClosure_iff_hasSum_digits (by norm_num : 1 ≤ (21:ℕ))
    witness_norm_gt_one).mpr
  let d : ℕ → ℤ := fun n => if n=0 then 10 else -21
  refine ⟨d,?_,?_⟩
  · intro n
    dsimp [d]
    split_ifs <;> norm_num
  · have hc : witness ≠ 0 := ne_zero_of_norm_ne_zero (by linarith [witness_norm_gt_one])
    have hc1 : witness ≠ 1 := by
      intro he
      have := congrArg Complex.re he
      norm_num [witness] at this
    have hz : ‖witness⁻¹‖ < 1 := by
      rw [norm_inv]
      exact (inv_lt_one₀ (by linarith [witness_norm_gt_one])).mpr witness_norm_gt_one
    have heq : (-21 : ℂ)*(witness⁻¹)^2*(1-witness⁻¹)⁻¹ = 1-10*witness⁻¹ := by
      have hz1 : (1 : ℂ)-witness⁻¹ ≠ 0 := by
        intro he
        have hi : witness⁻¹ = 1 := by linear_combination -he
        exact hc1 (inv_eq_one.mp hi)
      rw [← div_eq_mul_inv]
      apply (div_eq_iff hz1).mpr
      field_simp [hc]
      linear_combination -witness^2*witness_quadratic
    apply (hasSum_nat_add_iff' 1).mp
    have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left ((-21 : ℂ)*(witness⁻¹)^2)
    rw [heq] at hg
    convert hg using 1
    · ext n
      simp only [d, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
        Int.cast_neg, Int.cast_ofNat]
      ring
    · simp [d]

theorem witness_mem_core : witness ∈ coreClosure 21 :=
  GeometricInputs.nonreal_rootClosure_mem_core witness_mem_rootClosure witness_im_ne_zero

/-- A fully realized separator, with actual core points on each side. -/
theorem hasCoreSeparator_twenty_one : Classification.HasCoreSeparator 21 := by
  let U : Set ℂ := {c | (67/13 : ℝ) < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : Disjoint (frontier U) (coreClosure 21) := by
    apply Set.disjoint_left.mpr
    intro c hc
    have hx := frontier_lt_subset_eq continuous_const Complex.continuous_re hc
    exact vertical_not_mem_core hx.symm
  refine ⟨U,hU,hf,witness,1,witness_mem_core,?_,?_,?_⟩
  · change (67/13:ℝ) < witness.re
    rw [witness_re]
    norm_num
  · exact GeometricInputs.unit_circle_subset_coreClosure (by norm_num) (by simp)
  · change ¬ (67/13:ℝ) < (1:ℂ).re
    norm_num

theorem core_twenty_one_not_connected : ¬ IsConnected (coreClosure 21) :=
  Classification.core_separator_not_connected hasCoreSeparator_twenty_one

end ArithmeticTopology.HeightTwentyOneSeparator

#print axioms ArithmeticTopology.HeightTwentyOneSeparator.vertical_not_mem_core
