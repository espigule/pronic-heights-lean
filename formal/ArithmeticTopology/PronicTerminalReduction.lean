import ArithmeticTopology.PronicShoulderSelection
import ArithmeticTopology.PronicOuterWords

/-! Exact terminal-band selection and the complete finite/infinite range split. -/
noncomputable section
namespace ArithmeticTopology.PronicTerminalReduction
open PronicOuterWords

/-- All terminal parameters lie in the physical range used by the word estimates. -/
theorem physical_bounds {q x : ℝ} (hq : 4≤q) (hl : q-1/q^3≤x) (hr : x≤q) :
    q-1/2≤x ∧ 1<x ∧ x∈Set.Icc (q-1/q) q := by
  have hq0 : 0<q := by linarith
  have hq3 : (4:ℝ)^3≤q^3 := by gcongr
  have hc : 1/q^3≤1/2 := by
    apply (div_le_iff₀ (by positivity : 0<q^3)).mpr
    norm_num at hq3
    linarith
  have hci : 1/q^3≤1/q := by
    apply one_div_le_one_div_of_le hq0
    nlinarith [sq_nonneg (q-1)]
  exact ⟨by linarith,by linarith,by constructor <;> linarith⟩

/-- Every terminal point lies in the rational shoulder or in a selected band
of index at least four; both exact phase endpoints are retained. -/
theorem shoulder_or_band {q : ℤ} {x : ℝ} (hq : 4≤q)
    (hl : (q:ℝ)-1/(q:ℝ)^3≤x) (hr : x<(q:ℝ)) :
    x≤PronicShoulderSelection.endpoint q ∨
    ∃m : ℕ, 4≤m ∧ ((q:ℝ)-x)*x^(m-1)≤1/2 ∧
      1/2≤((q:ℝ)-x)*x^m ∧
      0≤leftPhase q x m ∧ 0≤rightPhase q x m := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  obtain ⟨m,hm,hprev,hnext,_⟩ := PronicBandSelection.terminal_crossing hqR hl hr
  by_cases he : m=3
  · subst m
    exact Or.inl (PronicShoulderSelection.initial_band hqR hl hr.le hnext)
  · right
    refine ⟨m,by omega,hprev.le,hnext,?_,?_⟩
    · dsimp [leftPhase,PronicPhaseNormalization.phase]
      linarith
    · simp only [rightPhase,PronicPhaseNormalization.phase,Nat.add_sub_cancel]
      linarith

/-- The analytic depths and their finite complement exhaust every selected
band. This split uses the sharpened thresholds of the checked central covers. -/
theorem ranges {q : ℤ} {m : ℕ} (_hq : 4≤q) (hm : 4≤m) :
    (96≤q ∧ 4≤m) ∨ (16≤q ∧ 5≤m) ∨ (8≤q ∧ 6≤m) ∨
    (q≤7 ∧ 11≤m) ∨
    (m=4 ∧ q≤95) ∨ (m=5 ∧ q≤15) ∨ (6≤m ∧ m≤10 ∧ q≤7) := by
  omega

end ArithmeticTopology.PronicTerminalReduction
#print axioms ArithmeticTopology.PronicTerminalReduction.physical_bounds
#print axioms ArithmeticTopology.PronicTerminalReduction.shoulder_or_band
#print axioms ArithmeticTopology.PronicTerminalReduction.ranges
