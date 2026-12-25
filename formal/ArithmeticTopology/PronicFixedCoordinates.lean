import ArithmeticTopology.PronicOuterWords
import ArithmeticTopology.PronicFixedLayerDrift

/-! Exact physical coordinates and genuine word indexing at fixed offsets. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicFixedCoordinates
open CentralWords PronicParabolicWords PronicPhaseNormalization PronicOuterWords

def fixedW (q : ℤ) (m i : ℕ) := W q m (m+i-2)
def fixedU (q : ℤ) (m i : ℕ) := U q (m+1) (m+i)
def centralW (q : ℤ) (x : ℝ) (m : ℕ) := x^m*leftPhase q x m
def centralU (q : ℤ) (x : ℝ) (m : ℕ) := x^(m+1)*rightPhase q x m

/-- A fixed capture coordinate forces its phase into the half window. -/
theorem phase_half {q x v : ℝ} {p : ℕ} (hq : 8≤q) (hx : q-1/2≤x)
    (hp : 4≤p) (hv : 0≤v) (hz : x^p*v≤2*q) : v≤1/2 := by
  have hx2 : 2≤x := by linarith
  have hx0 : 0<x := by linarith
  have hq0 : 0<q := by linarith
  have h3 : (8:ℝ)≤x^3 := by
    have he := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) hx2 3
    norm_num at he
    exact he
  have h4 : 8*x≤x^4 := by nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h3)]
  have h4p : x^4≤x^p := pow_le_pow_right₀ (by linarith : 1≤x) hp
  have hqp : 4*q≤x^p := by linarith
  have hm := mul_le_mul_of_nonneg_right hqp hv
  nlinarith

/-- Both actual left traces at fixed offset i. -/
theorem fixedW_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m i : ℕ) (hm : 2≤m) :
    let s := leftPhase q x m
    let z := x^(m+i)*s
    let u := ((q:ℝ)-x)*x^(m+i-1)/2
    (run x (1,1) (fixedW q m i)).2=(b q:ℝ)/(x-1)^2-1+z/(x-1)+
      u*((1+s)/(x-1)^2+(-(i:ℝ)-(2*(m:ℝ)+i-2)*s)/(x-1)) ∧
    (run x (1,1) (fixedW q m i)).1+(run x (1,1) (fixedW q m i)).2=
      (2-x)*(b q:ℝ)/(x-1)^2-2+z/(x-1)+
      u*((1+s)/(x-1)^2+(-(i:ℝ)-1-(2*(m:ℝ)+i-1)*s)/(x-1)) := by
  obtain ⟨hV,hS⟩ := W_trace q x hx m (m+i-2) hm
  have e1 : m+i-2+1=m+i-1 := by omega
  have e2 : m+i-2+2=m+i := by omega
  have eR : ((m+i-2:ℕ):ℝ)=(m:ℝ)+i-2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  dsimp only [fixedW]
  constructor <;> first | rw [hS] | rw [hV]
  all_goals rw [e1,e2,eR]; ring

/-- Both actual right traces at fixed offset i. -/
theorem fixedU_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m i : ℕ) (hm : 1≤m) :
    let t := rightPhase q x m
    let z := x^(m+i+1)*t
    let u := ((q:ℝ)-x)*x^(m+i)/2
    (run x (1,1) (fixedU q m i)).2=(b q:ℝ)/(x-1)^2-z/(x-1)+
      u*((1-t)/(x-1)^2+(-(i:ℝ)+(2*(m:ℝ)+i)*t)/(x-1)) ∧
    (run x (1,1) (fixedU q m i)).1+(run x (1,1) (fixedU q m i)).2=
      (2-x)*(b q:ℝ)/(x-1)^2-z/(x-1)+
      u*((1-t)/(x-1)^2+(-(i:ℝ)-1+(2*(m:ℝ)+i+1)*t)/(x-1)) := by
  obtain ⟨hV,hS⟩ := U_trace q x hx m (m+i) hm
  dsimp only [fixedU]
  constructor <;> first | rw [hS] | rw [hV]
  all_goals push_cast; ring

/-- The left phase determines the physical layer coefficient exactly. -/
theorem left_weight (q : ℤ) (x : ℝ) (m i : ℕ) (hm : 1≤m) :
    ((q:ℝ)-x)*x^(m+i-1)/2=(1-leftPhase q x m)*(x^i/4) := by
  dsimp [leftPhase,phase]
  rw [show m+i-1=(m-1)+i by omega,pow_add]
  ring

/-- The right phase determines the physical layer coefficient exactly. -/
theorem right_weight (q : ℤ) (x : ℝ) (m i : ℕ) :
    ((q:ℝ)-x)*x^(m+i)/2=(1+rightPhase q x m)*(x^i/4) := by
  dsimp [rightPhase,phase]
  rw [pow_add]
  ring

end ArithmeticTopology.PronicFixedCoordinates
#print axioms ArithmeticTopology.PronicFixedCoordinates.phase_half
#print axioms ArithmeticTopology.PronicFixedCoordinates.fixedW_trace
#print axioms ArithmeticTopology.PronicFixedCoordinates.fixedU_trace
#print axioms ArithmeticTopology.PronicFixedCoordinates.left_weight
#print axioms ArithmeticTopology.PronicFixedCoordinates.right_weight
