import ArithmeticTopology.PronicOuterThresholds
import ArithmeticTopology.PronicFixedLayerDrift

/-! The six affine fixed-seam cells and their exact conservative allowances. -/
noncomputable section
namespace ArithmeticTopology.PronicFixedCells
open PronicOuterThresholds PronicFixedLayerDrift

structure Cell where
  v : ℝ
  s : ℝ
  slope : ℝ
  eta : ℝ

def lowerV (q : ℝ) (c : Cell) := (c.v-tau0 q)/c.slope+c.eta
def lowerS (q : ℝ) (c : Cell) := (c.s-sigma0 q)/c.slope+c.eta
def upperV (q : ℝ) (c : Cell) := (c.v+tau0 q)/c.slope-c.eta
def upperS (q : ℝ) (c : Cell) := (c.s+sigma0 q)/c.slope-c.eta
def Inside (q : ℝ) (c : Cell) (T : ℝ) : Prop :=
  lowerV q c<T ∧ lowerS q c<T ∧ T<upperV q c ∧ T<upperS q c

def D4 (q : ℝ) := 1/(2*(q-1/2)^3)
def WCell (q : ℝ) (i : ℕ) (eta : ℝ) : Cell :=
  ⟨-1/(q-1)+layerV i q,-((q-1)^2+1)/(q-1)+layerS i q,q^i/(q-1),eta⟩
def UCell (q : ℝ) (i : ℕ) (eta : ℝ) : Cell :=
  ⟨(q-2)/(q-1)+layerV i q,-(q-2)^2/(q-1)+layerS i q,q^i/(q-1),eta⟩
def RCell (q : ℝ) (ell : ℕ) (eta : ℝ) : Cell :=
  let common := (q+1)/((q-1)*q^ell)+q^2*(3-2*q)/(4*(q-1)^2)
  ⟨-q/(q-1)+common,q*(q-2)/(q-1)+common-q^2/(4*(q-1)),q^2/(q-1),eta⟩

def W2 (q : ℝ) := WCell q 0 ((q-1)*4*D4 q)
def W1 (q : ℝ) := WCell q 1 ((q-1)*4*D4 q/q)
def R1 (q : ℝ) := RCell q 1 (15*D4 q/q)
def R0 (q : ℝ) := RCell q 0 (16*D4 q/q)
def P (q : ℝ) := UCell q 1 ((q-1)*4*D4 q/q)
def U1 (q : ℝ) := UCell q 0 ((q-1)*4*D4 q)
def WTarget (q : ℝ) := -q*Wlo q
def UTarget (q : ℝ) := q*Ulo q
def W2Target (q : ℝ) := WCell q 0 ((q-1)*4*D4 q+D4 q)
def U1Target (q : ℝ) := UCell q 0 ((q-1)*4*D4 q+q*D4 q)

/-- The endpoint inequalities control both actual trace coordinates after
an error bounded by the cell's declared endpoint allowance. -/
theorem inside_trace_bounds {q T V S E : ℝ} {c : Cell} (hslope : 0<c.slope)
    (hc : Inside q c T) (hE : E≤c.slope*c.eta)
    (hV : |V-(c.v-c.slope*T)|≤E) (hS : |S-(c.s-c.slope*T)|≤E) :
    |V|<tau0 q ∧ |S|<sigma0 q := by
  obtain ⟨hlV,hlS,huV,huS⟩ := hc
  change (c.v-tau0 q)/c.slope+c.eta<T at hlV
  change (c.s-sigma0 q)/c.slope+c.eta<T at hlS
  change T<(c.v+tau0 q)/c.slope-c.eta at huV
  change T<(c.s+sigma0 q)/c.slope-c.eta at huS
  have hlV' : c.v-tau0 q<(T-c.eta)*c.slope := (div_lt_iff₀ hslope).mp (by linarith)
  have hlS' : c.s-sigma0 q<(T-c.eta)*c.slope := (div_lt_iff₀ hslope).mp (by linarith)
  have huV' : (T+c.eta)*c.slope<c.v+tau0 q := (lt_div_iff₀ hslope).mp (by linarith)
  have huS' : (T+c.eta)*c.slope<c.s+sigma0 q := (lt_div_iff₀ hslope).mp (by linarith)
  obtain ⟨hVl,hVu⟩ := abs_le.mp hV
  obtain ⟨hSl,hSu⟩ := abs_le.mp hS
  constructor <;> apply abs_lt.mpr <;> constructor <;> nlinarith

end ArithmeticTopology.PronicFixedCells
#print axioms ArithmeticTopology.PronicFixedCells.inside_trace_bounds
