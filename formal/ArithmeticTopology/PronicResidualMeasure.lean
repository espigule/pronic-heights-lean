import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The literal Lebesgue length of the three pronic residual intervals. -/
noncomputable section
open Set MeasureTheory
namespace ArithmeticTopology.PronicResidualMeasure

def residual (q : ℝ) : Set ℝ :=
  Ioo (q-1/q^3) q ∪
    Ioo (q-1/(2*q^2)-1/(2*q^3)) (q-1/(2*q^2)+1/(3*q^3)) ∪
    Ioo (q-1/(2*q)-3/(4*q^3)) (q-1/(2*q)+3/(4*q^3))

theorem volume_residual {q : ℝ} (hq : 4≤q) :
    volume (residual q) = ENNReal.ofReal (10/(3*q^3)) := by
  have hq0 : 0<q := by linarith
  have hq3 : 0<q^3 := by positivity
  have hsep1 : q-1/(2*q^2)+1/(3*q^3)<q-1/q^3 := by
    have he : (q-1/q^3)-(q-1/(2*q^2)+1/(3*q^3))=(3*q-8)/(6*q^3) := by
      field_simp
      ring
    have hp : 0<(3*q-8)/(6*q^3) := div_pos (by linarith) (by positivity)
    linarith
  have hsep2 : q-1/(2*q)+3/(4*q^3)<q-1/(2*q^2)-1/(2*q^3) := by
    have he : (q-1/(2*q^2)-1/(2*q^3))-(q-1/(2*q)+3/(4*q^3))=
        (2*q^2-2*q-5)/(4*q^3) := by
      field_simp
      ring
    have hp : 0<(2*q^2-2*q-5)/(4*q^3) := div_pos (by nlinarith) (by positivity)
    linarith
  have hmiddle : q-1/(2*q^2)-1/(2*q^3)<q-1/(2*q^2)+1/(3*q^3) := by
    have hp : 0<1/(2*q^3) := by positivity
    have hp' : 0<1/(3*q^3) := by positivity
    linarith
  have hRM : Disjoint (Ioo (q-1/q^3) q)
      (Ioo (q-1/(2*q^2)-1/(2*q^3)) (q-1/(2*q^2)+1/(3*q^3))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have := hx.1
    have := hy.2
    linarith
  have hRL : Disjoint (Ioo (q-1/q^3) q)
      (Ioo (q-1/(2*q)-3/(4*q^3)) (q-1/(2*q)+3/(4*q^3))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have := hx.1
    have := hy.2
    linarith
  have hML : Disjoint
      (Ioo (q-1/(2*q^2)-1/(2*q^3)) (q-1/(2*q^2)+1/(3*q^3)))
      (Ioo (q-1/(2*q)-3/(4*q^3)) (q-1/(2*q)+3/(4*q^3))) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have := hx.1
    have := hy.2
    linarith
  rw [residual,measure_union (disjoint_union_left.mpr ⟨hRL,hML⟩) measurableSet_Ioo,
    measure_union hRM measurableSet_Ioo,Real.volume_Ioo,Real.volume_Ioo,Real.volume_Ioo]
  have hR : q-(q-1/q^3)=1/q^3 := by ring
  have hM : (q-1/(2*q^2)+1/(3*q^3))-(q-1/(2*q^2)-1/(2*q^3))=5/(6*q^3) := by
    field_simp
    ring
  have hL : (q-1/(2*q)+3/(4*q^3))-(q-1/(2*q)-3/(4*q^3))=3/(2*q^3) := by
    field_simp
    ring
  rw [hR,hM,hL,←ENNReal.ofReal_add (by positivity) (by positivity),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

end ArithmeticTopology.PronicResidualMeasure
#print axioms ArithmeticTopology.PronicResidualMeasure.volume_residual
