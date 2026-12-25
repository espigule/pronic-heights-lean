import ArithmeticTopology.PronicOuterThresholds

noncomputable section
namespace ArithmeticTopology.PronicLowOuterThresholds
open PronicOuterThresholds

def Wlo (q : ℝ) := (q+1)/(2*q)+(q-1)/220
def Whi (q : ℝ) := 1+(q-1)*tau0 q-(q-1)/220
def Ulo (q : ℝ) := q-2-(q-1)*tau0 q+(q-1)/220
def Uhi (q : ℝ) := q-2+(q-1)*tau0 q-(q-1)/220

theorem outer_overlaps {q : ℝ} (hq : 4≤q) (hq7 : q≤7) :
    q*Wlo q<Whi q ∧ q*Ulo q<Uhi q := by
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  have hc := mul_nonneg (sq_nonneg (q-4)) (show 0≤7-q by linarith)
  have hW : 0< -q^3+109*q^2-440*q+110 := by nlinarith [sq_nonneg (q-4)]
  have hU : 0< -q^3+219*q^2-330*q+110 := by nlinarith [sq_nonneg (q-4)]
  have eW : Whi q-q*Wlo q=(q-1)*(-q^3+109*q^2-440*q+110)/(220*q^2) := by
    unfold Whi Wlo tau0
    field_simp
    ring
  have eU : Uhi q-q*Ulo q=(q-1)*(-q^3+219*q^2-330*q+110)/(220*q^2) := by
    unfold Uhi Ulo tau0
    field_simp
    ring
  constructor
  · have he : 0<Whi q-q*Wlo q := by rw [eW]; exact div_pos (mul_pos ha hW) (by positivity)
    linarith
  · have he : 0<Uhi q-q*Ulo q := by rw [eU]; exact div_pos (mul_pos ha hU) (by positivity)
    linarith

theorem outer_lower_positive {q : ℝ} (hq : 4≤q) : 0<Wlo q ∧ 0<Ulo q := by
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  constructor
  · unfold Wlo; positivity
  · have he : Ulo q=(q^3+219*q^2-550*q+110)/(220*q^2) := by
      unfold Ulo tau0
      field_simp
      ring
    rw [he]
    apply div_pos _ (by positivity)
    have hc := mul_nonneg (sq_nonneg (q-4)) (show 0≤q-4 by linarith)
    nlinarith [sq_nonneg (q-4)]

theorem middle_seam {q x : ℝ} (hq : 4≤q) (hq7 : q≤7) (hx : 0<x) (hxq : x≤q) :
    0<Uhi q+x*Whi q-x*(x-1) := by
  have hid : Ulo q+Whi q=q-1 := by unfold Ulo Whi; ring
  have hWupper : Whi q<q-1 := by
    have := (outer_lower_positive hq).2
    linarith
  have hdiff : 0≤(q-x)*(q+x-1-Whi q) :=
    mul_nonneg (sub_nonneg.mpr hxq) (by linarith)
  have hgap := (outer_overlaps hq hq7).2
  nlinarith
end ArithmeticTopology.PronicLowOuterThresholds
#print axioms ArithmeticTopology.PronicLowOuterThresholds.outer_overlaps
#print axioms ArithmeticTopology.PronicLowOuterThresholds.outer_lower_positive
#print axioms ArithmeticTopology.PronicLowOuterThresholds.middle_seam
