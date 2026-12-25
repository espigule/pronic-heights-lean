import ArithmeticTopology.ShortWordRealA2
import ArithmeticTopology.ShortWordRealB2
import ArithmeticTopology.ShortWordRealA3
import ArithmeticTopology.ShortWordRealB3
import ArithmeticTopology.ShortWordRealL3
import ArithmeticTopology.ShortWordRealU3

noncomputable section
namespace ArithmeticTopology.ShortWordRealMargins

/-- The four literal trace margins for the polynomial extension to real q. -/
def FourMargins (q x : ℝ) (ds : List ℝ) : Prop :=
  0<marginV q x ds 1 ∧ 0<marginV q x ds (-1) ∧
    0<marginS q x ds 1 ∧ 0<marginS q x ds (-1)

private theorem interval_parameter {l u δ : ℝ} (hlu : l<u)
    (hl : l≤δ) (hu : δ≤u) :
    ∃t : ℝ, 0≤t ∧ t≤1 ∧ δ=l+(u-l)*t := by
  refine ⟨(δ-l)/(u-l),div_nonneg (by linarith) (by linarith),?_,?_⟩
  · apply (div_le_one (by linarith : 0<u-l)).mpr
    linarith
  · field_simp [ne_of_gt (sub_pos.mpr hlu)]

/-- Every real q>=4 and every point of the exact closed A2 delta interval
has all four strictly positive margins. -/
theorem A2_interval {q δ : ℝ} (hq : 4≤q)
    (hl : lowerA2 q≤δ) (hu : δ≤upperA2 q) :
    FourMargins q (q-δ) (wordA2 q) := by
  have hq0 : 0<q := by linarith
  have he : upperA2 q-lowerA2 q=(2*q^2-5*q+4)/(4*q^3) := by
    unfold upperA2 lowerA2
    field_simp
    ring
  have hp : 0<(2*q^2-5*q+4)/(4*q^3) := div_pos (by nlinarith) (by positivity)
  have hlu : lowerA2 q<upperA2 q := by linarith
  obtain ⟨t,ht0,ht1,ht⟩ := interval_parameter hlu hl hu
  have hx : q-δ=coordA2 q t := by unfold coordA2; rw [←ht]
  rw [hx]
  exact ⟨A2_Vplus hq ht0 ht1,A2_Vminus hq ht0 ht1,
    A2_Splus hq ht0 ht1,A2_Sminus hq ht0 ht1⟩

/-- Every real q>=4 and every point of the exact closed B2 delta interval
has all four strictly positive margins. -/
theorem B2_interval {q δ : ℝ} (hq : 4≤q)
    (hl : lowerB2 q≤δ) (hu : δ≤upperB2 q) :
    FourMargins q (q-δ) (wordB2 q) := by
  have hq0 : 0<q := by linarith
  have he : upperB2 q-lowerB2 q=(q-1)/(2*q^2) := by
    unfold upperB2 lowerB2
    field_simp
    ring
  have hp : 0<(q-1)/(2*q^2) := div_pos (by nlinarith) (by positivity)
  have hlu : lowerB2 q<upperB2 q := by linarith
  obtain ⟨t,ht0,ht1,ht⟩ := interval_parameter hlu hl hu
  have hx : q-δ=coordB2 q t := by unfold coordB2; rw [←ht]
  rw [hx]
  exact ⟨B2_Vplus hq ht0 ht1,B2_Vminus hq ht0 ht1,
    B2_Splus hq ht0 ht1,B2_Sminus hq ht0 ht1⟩

/-- Every real q>=4 and every point of the exact closed A3 delta interval
has all four strictly positive margins. -/
theorem A3_interval {q δ : ℝ} (hq : 4≤q)
    (hl : lowerA3 q≤δ) (hu : δ≤upperA3 q) :
    FourMargins q (q-δ) (wordA3 q) := by
  have hq0 : 0<q := by linarith
  have he : upperA3 q-lowerA3 q=(3*q-8)/(6*q^3) := by
    unfold upperA3 lowerA3
    field_simp
    ring
  have hp : 0<(3*q-8)/(6*q^3) := div_pos (by nlinarith) (by positivity)
  have hlu : lowerA3 q<upperA3 q := by linarith
  obtain ⟨t,ht0,ht1,ht⟩ := interval_parameter hlu hl hu
  have hx : q-δ=coordA3 q t := by unfold coordA3; rw [←ht]
  rw [hx]
  exact ⟨A3_Vplus hq ht0 ht1,A3_Vminus hq ht0 ht1,
    A3_Splus hq ht0 ht1,A3_Sminus hq ht0 ht1⟩

/-- Every real q>=4 and every point of the exact closed B3 delta interval
has all four strictly positive margins. -/
theorem B3_interval {q δ : ℝ} (hq : 4≤q)
    (hl : lowerB3 q≤δ) (hu : δ≤upperB3 q) :
    FourMargins q (q-δ) (wordB3 q) := by
  have hq0 : 0<q := by linarith
  have he : upperB3 q-lowerB3 q=(q-1)/(2*q^3) := by
    unfold upperB3 lowerB3
    field_simp
    ring
  have hp : 0<(q-1)/(2*q^3) := div_pos (by nlinarith) (by positivity)
  have hlu : lowerB3 q<upperB3 q := by linarith
  obtain ⟨t,ht0,ht1,ht⟩ := interval_parameter hlu hl hu
  have hx : q-δ=coordB3 q t := by unfold coordB3; rw [←ht]
  rw [hx]
  exact ⟨B3_Vplus hq ht0 ht1,B3_Vminus hq ht0 ht1,
    B3_Splus hq ht0 ht1,B3_Sminus hq ht0 ht1⟩

/-- Every real q>=4 and every point of the exact closed L3 delta interval
has all four strictly positive margins. -/
theorem L3_interval {q δ : ℝ} (hq : 4≤q)
    (hl : lowerL3 q≤δ) (hu : δ≤upperL3 q) :
    FourMargins q (q-δ) (wordL3 q) := by
  have hq0 : 0<q := by linarith
  have he : upperL3 q-lowerL3 q=(q-3)/(4*q^3) := by
    unfold upperL3 lowerL3
    field_simp
    ring
  have hp : 0<(q-3)/(4*q^3) := div_pos (by nlinarith) (by positivity)
  have hlu : lowerL3 q<upperL3 q := by linarith
  obtain ⟨t,ht0,ht1,ht⟩ := interval_parameter hlu hl hu
  have hx : q-δ=coordL3 q t := by unfold coordL3; rw [←ht]
  rw [hx]
  exact ⟨L3_Vplus hq ht0 ht1,L3_Vminus hq ht0 ht1,
    L3_Splus hq ht0 ht1,L3_Sminus hq ht0 ht1⟩

/-- Every real q>=4 and every point of the exact closed U3 delta interval
has all four strictly positive margins. -/
theorem U3_interval {q δ : ℝ} (hq : 4≤q)
    (hl : lowerU3 q≤δ) (hu : δ≤upperU3 q) :
    FourMargins q (q-δ) (wordU3 q) := by
  have hq0 : 0<q := by linarith
  have he : upperU3 q-lowerU3 q=(2*q-3)/(4*q^3) := by
    unfold upperU3 lowerU3
    field_simp
    ring
  have hp : 0<(2*q-3)/(4*q^3) := div_pos (by nlinarith) (by positivity)
  have hlu : lowerU3 q<upperU3 q := by linarith
  obtain ⟨t,ht0,ht1,ht⟩ := interval_parameter hlu hl hu
  have hx : q-δ=coordU3 q t := by unfold coordU3; rw [←ht]
  rw [hx]
  exact ⟨U3_Vplus hq ht0 ht1,U3_Vminus hq ht0 ht1,
    U3_Splus hq ht0 ht1,U3_Sminus hq ht0 ht1⟩

end ArithmeticTopology.ShortWordRealMargins
#print axioms ArithmeticTopology.ShortWordRealMargins.A2_interval
#print axioms ArithmeticTopology.ShortWordRealMargins.B2_interval
#print axioms ArithmeticTopology.ShortWordRealMargins.A3_interval
#print axioms ArithmeticTopology.ShortWordRealMargins.B3_interval
#print axioms ArithmeticTopology.ShortWordRealMargins.L3_interval
#print axioms ArithmeticTopology.ShortWordRealMargins.U3_interval
