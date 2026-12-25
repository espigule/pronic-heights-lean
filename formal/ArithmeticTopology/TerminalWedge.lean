import ArithmeticTopology.TerminalRenewal
import Mathlib.Algebra.Order.Floor.Ring

/-! Concrete one-step reduction from the terminal rectangle to the paired wedge. -/
noncomputable section
namespace ArithmeticTopology.TerminalWedge
open CentralWords TerminalRenewal

def rectangle (x : ℝ) (s : ℝ × ℝ) : Prop :=
  |s.1| ≤ 3/(x-1) ∧ |s.2| ≤ radiusV x

/-- A rectangle state in the upper half-plane either returns in one legal
step, or two legal consecutive digits produce the exact adjacent wedge pair.
Neither a rounding choice nor the failure-to-return implication is assumed. -/
theorem rectangle_to_wedge {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3)
    (s : ℝ × ℝ) (hs : rectangle x s) (hv : 0 ≤ s.2) :
    ∃ k : ℤ, |k| ≤ 6 ∧ |k-1| ≤ 6 ∧
      (rectangle x (step x s k) ∨
        ∃ u w : ℝ, 0 < w ∧ w ≤ u ∧ u < wedgeWidth x ∧
          step x s (k-1) = (centerP x+u,radiusV x+w) ∧
          step x s k = (centerP x+u-1,radiusV x+w-1)) := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hr2 : 0 < (x-1)^2 := by positivity
  have hrne := hr0.ne'
  have hB0 : 1/2 ≤ radiusV x := by
    rw [radiusV,le_div_iff₀ hr2]
    nlinarith
  have hB1 : radiusV x ≤ 1 := by
    rw [radiusV,div_le_iff₀ hr2]
    nlinarith
  have hBA : radiusV x ≤ 3/(x-1) := by
    rw [radiusV,div_le_div_iff₀ hr2 hr0]
    nlinarith
  have hXA : x*(3/(x-1)) < 5 := by
    rw [← mul_div_assoc,div_lt_iff₀ hr0]
    linarith
  have hupper : x*(3/(x-1))+(x-1)*radiusV x < 6 := by
    have he : x*(3/(x-1))+(x-1)*radiusV x = (3*x+2)/(x-1) := by
      dsimp [radiusV]
      field_simp [hrne]
      ring
    rw [he,div_lt_iff₀ hr0]
    linarith
  have hP := abs_le.mp hs.1
  have hV := abs_le.mp hs.2
  let y := x*s.1+x*s.2-radiusV x
  let k : ℤ := Int.ceil y
  have hk0 : y ≤ (k:ℝ) := Int.le_ceil y
  have hk1 : (k:ℝ) < y+1 := Int.ceil_lt_add_one y
  have hy0 : -6 < y := by
    have hp := mul_le_mul_of_nonneg_left hP.1 hx.le
    have hvs := mul_nonneg hx.le hv
    dsimp [y]
    nlinarith
  have hy1 : y < 6 := by
    have hp := mul_le_mul_of_nonneg_left hP.2 hx.le
    have hvs := mul_le_mul_of_nonneg_left hV.2 hx.le
    dsimp [y]
    nlinarith
  have hklo : (-6:ℤ) < k := by
    have hkreal : (-6:ℝ) < (k:ℝ) := lt_of_lt_of_le hy0 hk0
    exact_mod_cast hkreal
  have hkhi : k ≤ 6 := by
    apply Int.ceil_le.mpr
    norm_num
    exact hy1.le
  have hkabs : |k| ≤ 6 := by rw [abs_le]; omega
  have hkprev : |k-1| ≤ 6 := by rw [abs_le]; omega
  let P := x*s.1-(k:ℝ)
  let V := x*s.2+P
  have hstep : step x s k = (P,V) := by
    apply Prod.ext
    all_goals dsimp [step,P,V]
    all_goals ring
  have hstepPrev : step x s (k-1) = (P+1,V+1) := by
    apply Prod.ext <;> dsimp [step,P,V] <;> push_cast <;> ring
  have hpupper : P ≤ -x*s.2+radiusV x := by dsimp [y] at hk0; dsimp [P]; linarith
  have hplower : -x*s.2+radiusV x-1 < P := by dsimp [y] at hk1; dsimp [P]; linarith
  have hpA : P ≤ 3/(x-1) := by
    apply hpupper.trans
    calc
      -x*s.2+radiusV x ≤ 0+radiusV x :=
        add_le_add_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) hv) _
      _ = radiusV x := zero_add _
      _ ≤ 3/(x-1) := hBA
  have hvlower : radiusV x-1 < V := by dsimp [V]; linarith
  have hvB : V ≤ radiusV x := by dsimp [V]; linarith
  have hvabs : |V| ≤ radiusV x := by rw [abs_le]; constructor <;> linarith
  refine ⟨k,hkabs,hkprev,?_⟩
  by_cases hpl : -(3/(x-1)) ≤ P
  · apply Or.inl
    rw [hstep]
    exact ⟨abs_le.mpr ⟨hpl,hpA⟩,hvabs⟩
  · apply Or.inr
    let u := P+1-centerP x
    let w := V+1-radiusV x
    have hw0 : 0 < w := by dsimp [w]; linarith
    have hfix : x*radiusV x+centerP x = radiusV x := by
      dsimp [radiusV,centerP]
      field_simp [hrne]
      ring
    have hwu : w ≤ u := by
      have hh := mul_le_mul_of_nonneg_left hV.2 hx.le
      dsimp [w,u,V]
      linarith
    have huW : u < wedgeWidth x := by
      have hpl' : P < -(3/(x-1)) := lt_of_not_ge hpl
      dsimp [u,centerP,wedgeWidth]
      simp only [div_eq_mul_inv] at hpl' ⊢
      linarith
    refine ⟨u,w,hw0,hwu,huW,?_,?_⟩
    · rw [hstepPrev]
      apply Prod.ext <;> dsimp [u,w] <;> ring
    · rw [hstep]
      apply Prod.ext <;> dsimp [u,w] <;> ring

/-- Reflection changes the signs of actual states and digits. -/
theorem step_reflection (x : ℝ) (s : ℝ × ℝ) (d : ℤ) :
    step x (-s.1,-s.2) (-d) = (-(step x s d).1,-(step x s d).2) := by
  apply Prod.ext <;> dsimp [step] <;> push_cast <;> ring

/-- Reflection preserves the target rectangle. -/
theorem rectangle_reflection (x : ℝ) (s : ℝ × ℝ) :
    rectangle x (-s.1,-s.2) ↔ rectangle x s := by
  simp [rectangle]

end ArithmeticTopology.TerminalWedge
#print axioms ArithmeticTopology.TerminalWedge.rectangle_to_wedge
#print axioms ArithmeticTopology.TerminalWedge.step_reflection
#print axioms ArithmeticTopology.TerminalWedge.rectangle_reflection
