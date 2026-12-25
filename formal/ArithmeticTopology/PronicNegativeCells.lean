import ArithmeticTopology.PronicNegativeError
import ArithmeticTopology.LowQGuardCells
import ArithmeticTopology.PronicLowFixedScale
import ArithmeticTopology.PronicOuterCapture

set_option maxHeartbeats 2400000
noncomputable section
namespace ArithmeticTopology.PronicNegativeCells
open PronicFixedCells PronicNegativeLayerDrift PronicOuterThresholds
open PronicCentralCells LowQGuardCells

def wCell (q : ℝ) (k : ℕ) (eta : ℝ) : Cell :=
  ⟨-1/(q-1)+layer q k k,-((q-1)^2+1)/(q-1)+layer q k ((k:ℝ)-1),
    1/((q-1)*q^k),eta⟩
def uCell (q : ℝ) (k : ℕ) (eta : ℝ) : Cell :=
  ⟨(q-2)/(q-1)+layer q k k,-(q-2)^2/(q-1)+layer q k ((k:ℝ)-1),
    1/((q-1)*q^k),eta⟩

private theorem cell_ext {c d : Cell} (hv : c.v=d.v) (hs : c.s=d.s)
    (hp : c.slope=d.slope) (he : c.eta=d.eta) : c=d := by
  cases c; cases d; simp_all

theorem cell_formulas {q eta : ℝ} {k : ℕ} (hq : 4≤q) (hk0 : 1≤k) (hk : k≤2) :
    W q (k+2) eta=wCell q k eta ∧ U q (k+1) eta=uCell q k eta := by
  have hq0 : q≠0 := by linarith
  have hq1 : q-1≠0 := by linarith
  interval_cases k <;> constructor <;> apply cell_ext <;>
    norm_num [W,U,inverseIter,inverseB,baseP,traceStep,wCell,uCell,layer] <;>
    field_simp [hq0,hq1] <;> ring

theorem physical_caps {q : ℤ} {k : ℕ} {eta Z : ℝ} (hq : 4≤q) (hq7 : q≤7)
    (hk0 : 1≤k) (hk : k≤2) (heta : 0≤eta) :
    (Inside q (wCell q k eta) (-Z) → Z<2*(q:ℝ)*((q:ℝ)-1/2)^k) ∧
    (Inside q (uCell q k eta) Z → Z<2*(q:ℝ)*((q:ℝ)-1/2)^k) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have ha : 0<(q:ℝ)-1 := by linarith
  have hqp : (0:ℝ)<q := by linarith
  have hp : 0<1/(((q:ℝ)-1)*(q:ℝ)^k) := by positivity
  have hE : (0:ℝ)≤1/(((q:ℝ)-1)*(q:ℝ)^k)*eta := mul_nonneg hp.le heta
  constructor
  · intro hc
    have hv := (inside_trace_bounds (V:=(wCell q k eta).v-(wCell q k eta).slope*(-Z))
      (S:=(wCell q k eta).s-(wCell q k eta).slope*(-Z)) hp hc hE (by simp) (by simp)).1
    have hu := (abs_lt.mp hv).2
    interval_cases q <;> interval_cases k <;>
      norm_num [wCell,layer,tau0] at hu ⊢ <;> linarith
  · intro hc
    have hv := (inside_trace_bounds (V:=(uCell q k eta).v-(uCell q k eta).slope*Z)
      (S:=(uCell q k eta).s-(uCell q k eta).slope*Z) hp hc hE (by simp) (by simp)).1
    have hl := (abs_lt.mp hv).1
    interval_cases q <;> interval_cases k <;>
      norm_num [uCell,layer,tau0] at hl ⊢ <;> linarith

end ArithmeticTopology.PronicNegativeCells
#print axioms ArithmeticTopology.PronicNegativeCells.cell_formulas
#print axioms ArithmeticTopology.PronicNegativeCells.physical_caps
