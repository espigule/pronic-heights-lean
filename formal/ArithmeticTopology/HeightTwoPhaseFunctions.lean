import ArithmeticTopology.HeightTwoPhaseDynamics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Ring.Abs

noncomputable section
namespace ArithmeticTopology.HeightTwoPhaseFunctions
open HeightTwoPhaseDynamics

def hOne (r x : ℝ) : ℝ := x^2+(r-1)*x+r^2-r-1
def eta (r x : ℝ) : ℝ := hOne r x^2/denom x
def etaSlope (r x : ℝ) : ℝ :=
  (2*hOne r x*(2*x+r-1)*denom x-3*x^2*(hOne r x)^2)/(denom x)^2
def phaseConstant (r : ℝ) : ℝ := 16+52*r-32*r^2

theorem fixedP_at_root {r : ℝ} (hr : cubic r=0) (hd : denom r≠0) :
    fixedP r=2-r^2 := by
  dsimp [fixedP]
  apply (div_eq_iff hd).mpr
  dsimp [denom,cubic] at *
  linear_combination (r^2+r)*hr

theorem fixedV_at_root {r : ℝ} (hr : cubic r=0) (hd : denom r≠0) :
    fixedV r=5+2*r-2*r^2 := by
  dsimp [fixedV]
  apply (div_eq_iff (pow_ne_zero 2 hd)).mpr
  dsimp [denom,cubic] at *
  linear_combination (2*r^5-3*r^3-5*r^2-3*r+3)*hr

theorem phaseConstant_identity {r : ℝ} (hr : cubic r=0) (hd : denom r≠0) :
    phaseConstant r*r^3=2*r*eta r r := by
  dsimp [phaseConstant,eta,hOne]
  field_simp [hd]
  dsimp [denom,cubic] at *
  linear_combination -(32*r^5-20*r^4-4*r^3-6*r^2-2*r)*hr

theorem pi_identity {r x : ℝ} (hr : cubic r=0) :
    pi x=(r-x)^2*eta r x := by
  dsimp [pi,eta,hOne]
  rw [cubic_factor hr]
  ring

theorem omega_identity {r x : ℝ} (hr : cubic r=0) (hd : denom x≠0) :
    omega x= -2*x*(r-x)*eta r x+(r-x)^2*(eta r x+x*etaSlope r x) := by
  dsimp [omega,pi,eta,etaSlope]
  rw [cubic_factor hr]
  dsimp [hOne]
  field_simp [hd]
  ring

theorem phaseConstant_bounds {r : ℝ} (hr0 : 183/100≤r) (hr1 : r≤46/25) :
    0<phaseConstant r ∧ phaseConstant r<4 := by
  have hs : r^2≤(46/25:ℝ)^2 := by nlinarith
  dsimp [phaseConstant]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (r-183/100)]

theorem hOne_difference (r x : ℝ) :
    hOne r r-hOne r x=(r-x)*(x+2*r-1) := by
  dsimp [hOne]
  ring

theorem denom_difference (r x : ℝ) :
    denom r-denom x=(r-x)*(r^2+r*x+x^2) := by
  dsimp [denom]
  ring

end ArithmeticTopology.HeightTwoPhaseFunctions
