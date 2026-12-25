import ArithmeticTopology.PronicBulk

/-! Explicit pronic limiting thresholds and positive outer-layer overlaps. -/
noncomputable section
namespace ArithmeticTopology.PronicOuterThresholds

def tau0 (q : ℝ) := 1-2/q+1/(2*q^2)
def sigma0 (q : ℝ) := q-1+1/(2*q)
def Wlo (q : ℝ) := (q+1)/(2*q)+(q-1)/(5*q)
def Whi (q : ℝ) := 1+(q-1)*tau0 q-(q-1)/(5*q)
def Ulo (q : ℝ) := q-2-(q-1)*tau0 q+(q-1)/(5*q)
def Uhi (q : ℝ) := q-2+(q-1)*tau0 q-(q-1)/(5*q)

/-- The actual strip radii at x≤q dominate their displayed limiting values. -/
theorem radii_dominate {h : ℕ} {q x : ℝ} (hq : 3≤q) (hx : 0<x)
    (hxq : x≤q) (hh : (h:ℝ)=q*(q-1)) :
    tau0 q≤StripInvariance.tau h x x ∧ sigma0 q≤StripInvariance.sigma h x := by
  have hq0 : 0<q := by linarith
  have hN : 2*q≤2*q*(q-1)+1 := by nlinarith
  have hbase : 0≤(2*q*(q-1)+1)*(q+x)-2*x*q := by
    have hp := mul_le_mul_of_nonneg_right hN (show 0≤q+x by linarith)
    nlinarith
  have hp := mul_nonneg (sub_nonneg.mpr hxq) hbase
  have ht : tau0 q=(2*q*(q-1)+1-2*q)/(2*q^2) := by
    unfold tau0
    field_simp
    ring
  have hs : sigma0 q=(2*q*(q-1)+1)/(2*q) := by
    unfold sigma0
    field_simp
    ring
  constructor
  · rw [ht,StripInvariance.tau,hh,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [hs,StripInvariance.sigma,hh,div_le_div_iff₀ (by positivity) (by positivity)]
    have hn : 0≤2*q*(q-1)+1 := by nlinarith
    have hp := mul_nonneg (sub_nonneg.mpr hxq) hn
    nlinarith

theorem W_overlap_identity {q : ℝ} (hq : q≠0) :
    Whi q-q*Wlo q=(q-1)*(3*q^2-22*q+5)/(10*q^2) := by
  unfold Whi Wlo tau0
  field_simp [hq]
  ring

theorem U_overlap_identity {q : ℝ} (hq : q≠0) :
    Uhi q-q*Ulo q=(q-1)*(8*q^2-17*q+5)/(10*q^2) := by
  unfold Uhi Ulo tau0
  field_simp [hq]
  ring

/-- Consecutive variable layers overlap with a strict positive margin. -/
theorem outer_overlaps {q : ℝ} (hq : 8≤q) :
    q*Wlo q<Whi q ∧ q*Ulo q<Uhi q := by
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  have hW : 0<3*q^2-22*q+5 := by nlinarith [sq_nonneg (q-8)]
  have hU : 0<8*q^2-17*q+5 := by nlinarith [sq_nonneg (q-8)]
  have h1 : 0<Whi q-q*Wlo q := by
    rw [W_overlap_identity hq0.ne']
    exact div_pos (mul_pos ha hW) (by positivity)
  have h2 : 0<Uhi q-q*Ulo q := by
    rw [U_overlap_identity hq0.ne']
    exact div_pos (mul_pos ha hU) (by positivity)
  exact ⟨by linarith,by linarith⟩

/-- Both overlap chains have positive lower endpoints. -/
theorem outer_lower_positive {q : ℝ} (hq : 8≤q) : 0<Wlo q ∧ 0<Ulo q := by
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  constructor
  · unfold Wlo
    positivity
  · have he : Ulo q=(12*q^2-27*q+5)/(10*q^2) := by
      unfold Ulo tau0
      field_simp [hq0.ne']
      ring
    rw [he]
    apply div_pos _ (by positivity)
    nlinarith [sq_nonneg (q-8)]

/-- The left/right layer chains overlap under the actual phase transition. -/
theorem middle_seam {q x : ℝ} (hq : 8≤q) (hx : 0<x) (hxq : x≤q) :
    0<Uhi q+x*Whi q-x*(x-1) := by
  have hq0 : 0<q := by linarith
  have hid : Ulo q+Whi q=q-1 := by unfold Ulo Whi; ring
  have hWupper : Whi q<q-1 := by
    have := (outer_lower_positive hq).2
    linarith
  have hdiff : 0≤(q-x)*(q+x-1-Whi q) :=
    mul_nonneg (sub_nonneg.mpr hxq) (by linarith)
  have hgap := (outer_overlaps hq).2
  nlinarith

end ArithmeticTopology.PronicOuterThresholds
#print axioms ArithmeticTopology.PronicOuterThresholds.radii_dominate
#print axioms ArithmeticTopology.PronicOuterThresholds.W_overlap_identity
#print axioms ArithmeticTopology.PronicOuterThresholds.U_overlap_identity
#print axioms ArithmeticTopology.PronicOuterThresholds.outer_overlaps
#print axioms ArithmeticTopology.PronicOuterThresholds.outer_lower_positive
#print axioms ArithmeticTopology.PronicOuterThresholds.middle_seam
