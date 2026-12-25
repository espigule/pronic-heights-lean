import ArithmeticTopology.HeightTwoSuffixBounds
import ArithmeticTopology.HeightTwoErrorBudget

noncomputable section
namespace ArithmeticTopology.HeightTwoDiamondTransfer
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseFunctions HeightTwoPhaseScale
open HeightTwoSuffixBounds HeightTwoErrorBudget

def limitingPV (r t : ℝ) : ℝ×ℝ :=
  (2-r^2,5+2*r-2*r^2-phaseConstant r*t)

def diamondSize (s : ℝ×ℝ) : ℝ := |5*s.2/7|+|2*s.1/3+7*s.2/15|

theorem diamondSize_eq (s : ℝ×ℝ) :
    diamondSize s=|5*(sv s).2/7|+|2*(sv s).1/3-(sv s).2/5| := by
  dsimp [diamondSize,sv]
  congr 1
  congr 1
  ring

theorem diamondSize_perturbation {s t : ℝ×ℝ} {E : ℝ}
    (hS : |(sv s).1-(sv t).1|≤E) (hV : |(sv s).2-(sv t).2|≤E) :
    diamondSize s≤diamondSize t+(166/105)*E := by
  rw [diamondSize_eq,diamondSize_eq]
  have he1 : 5*(sv s).2/7=5*(sv t).2/7+(5/7)*((sv s).2-(sv t).2) := by ring
  have he2 : 2*(sv s).1/3-(sv s).2/5=
      (2*(sv t).1/3-(sv t).2/5)+(2/3)*((sv s).1-(sv t).1)-(1/5)*((sv s).2-(sv t).2) := by ring
  have h1 := abs_add (5*(sv t).2/7) ((5/7)*((sv s).2-(sv t).2))
  have h2 := abs_add (2*(sv t).1/3-(sv t).2/5) ((2/3)*((sv s).1-(sv t).1))
  have h3 := abs_sub ((2*(sv t).1/3-(sv t).2/5)+(2/3)*((sv s).1-(sv t).1))
    ((1/5)*((sv s).2-(sv t).2))
  rw [he1,he2]
  norm_num [abs_mul,abs_div] at h1 h2 h3 ⊢
  linarith

theorem limiting_bounds {r t : ℝ} (hr0 : 183/100≤r) (hr1 : r≤46/25)
    (ht0 : 0≤t) (ht1 : t≤(9/80)*r^3) :
    |(sv (limitingPV r t)).1|≤5 ∧ |(sv (limitingPV r t)).2|≤5 := by
  have hr : 0≤r := by linarith
  have hr2 := pow_le_pow_left₀ hr hr1 2
  have hr2lo := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤183/100) hr0 2
  have hr3 := pow_le_pow_left₀ hr hr1 3
  have hC := phaseConstant_bounds hr0 hr1
  have ht : t≤1 := by norm_num at hr3; nlinarith
  have hCt0 : 0≤phaseConstant r*t := mul_nonneg hC.1.le ht0
  have hCt1 : phaseConstant r*t≤4 :=
    (mul_le_mul hC.2.le ht ht0 (by norm_num : (0:ℝ)≤4)).trans (by norm_num)
  dsimp [sv,limitingPV]
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith

theorem limiting_at_root {r t : ℝ} (hr : cubic r=0) (hr0 : 1<r) :
    limitingPV r t=(fixedP r,fixedV r-phaseConstant r*t) := by
  have hd : denom r≠0 := ne_of_gt (denom_pos hr0)
  rw [fixedP_at_root hr hd,fixedV_at_root hr hd]
  rfl

theorem diamond_of_size {s : ℝ×ℝ} (hs : diamondSize s≤1) : HeightTwoDiamond.diamond s := by
  simpa only [HeightTwoDiamond.diamond,HeightTwoDiamond.coord,diamondSize,
    div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hs

end ArithmeticTopology.HeightTwoDiamondTransfer
