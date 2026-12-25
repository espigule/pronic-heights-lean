import ArithmeticTopology.PronicTerminalReduction
import ArithmeticTopology.PronicLowFixedScale

/-! Literal phase bounds on the closed, two-sided terminal phase band. -/
noncomputable section
namespace ArithmeticTopology.PronicClosedPhaseBounds
open PronicOuterWords

theorem band_bounds {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q) (hm : 4≤m)
    (hl : (q:ℝ)-1/(q:ℝ)^3≤x) (hr : x<(q:ℝ))
    (hp : ((q:ℝ)-x)*x^(m-1)≤1/2) (hn : 1/2≤((q:ℝ)-x)*x^m) :
    0≤leftPhase q x m ∧ leftPhase q x m<1 ∧
    0≤rightPhase q x m ∧ rightPhase q x m≤x-1 ∧
    0<(q:ℝ)-x ∧ (q:ℝ)-x≤1/(2*((q:ℝ)-1/2)^(m-1)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨hxl,hx,_⟩:=PronicTerminalReduction.physical_bounds hqR hl hr.le
  have hx0 : 0<x := by linarith
  have hd : 0<(q:ℝ)-x := by linarith
  have hphase : 0<((q:ℝ)-x)*x^(m-1) := mul_pos hd (pow_pos hx0 _)
  have hs : 0≤leftPhase q x m := by
    dsimp [leftPhase,PronicPhaseNormalization.phase]
    linarith
  have he : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
  have hmul := mul_le_mul_of_nonneg_right hp hx0.le
  have ht : rightPhase q x m=2*((q:ℝ)-x)*x^m-1 := by
    simp only [rightPhase,PronicPhaseNormalization.phase,Nat.add_sub_cancel]
    ring
  refine ⟨hs,?_,?_,?_,hd,PronicLowFixedScale.phase_displacement hq hxl hr.le hs⟩
  · dsimp [leftPhase,PronicPhaseNormalization.phase]
    linarith
  · rw [ht]
    linarith
  · rw [ht,he]
    nlinarith only [hmul]

end ArithmeticTopology.PronicClosedPhaseBounds
#print axioms ArithmeticTopology.PronicClosedPhaseBounds.band_bounds
