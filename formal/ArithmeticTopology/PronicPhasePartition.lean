import ArithmeticTopology.PronicOuterLayerCover
import ArithmeticTopology.PronicFixedCoordinates
import ArithmeticTopology.PronicCentralWords
import ArithmeticTopology.PronicFixedCells

/-! An exact physical-phase partition, independent of finite-cover data. -/
noncomputable section
namespace ArithmeticTopology.PronicPhasePartition
open PronicOuterWords PronicOuterThresholds PronicFixedCoordinates PronicFixedCells

/-- The two central coordinates are precisely the signed neighbouring
parabolic coordinates. -/
theorem central_coordinates (q : ℤ) (x : ℝ) (m : ℕ) :
    PronicCentralWords.T q x m = -centralW q x m ∧
    PronicCentralWords.T q x (m+1) = centralU q x m := by
  dsimp [PronicCentralWords.T,centralW,centralU,leftPhase,rightPhase,
    PronicPhaseNormalization.phase]
  simp only [Nat.add_sub_cancel]
  constructor <;> ring

/-- The variable layers and the three closed endpoint ranges cover every
selected terminal band. The variable branch already gives actual interior. -/
theorem high_alternatives {q : ℤ} {x : ℝ} {m : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 4≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) ∨
    (WTarget q≤PronicCentralWords.T q x m ∧ PronicCentralWords.T q x m≤-1/2) ∨
    (-(1:ℝ)/2≤PronicCentralWords.T q x m ∧ PronicCentralWords.T q x m≤0) ∨
    (0≤centralU q x m ∧ centralU q x m≤UTarget q) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  obtain ⟨hW,hU⟩ := PronicOuterThresholds.outer_lower_positive hqR
  by_cases hl : Wlo q≤x^(m-1)*leftPhase q x m
  · by_cases hr : Ulo q≤x^m*rightPhase q x m
    · exact Or.inl (PronicOuterLayerCover.variable_region_interior hq hx hxq hm hs ht hl hr)
    · right; right; right
      have hstep : centralU q x m=x*(x^m*rightPhase q x m) := by
        dsimp [centralU]; rw [pow_succ]; ring
      have hb := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hr)) hx0.le
      have hqbound := mul_le_mul_of_nonneg_right hxq hU.le
      rw [hstep]
      exact ⟨by positivity,by dsimp [UTarget]; linarith⟩
  · have hpow : x^m=x*x^(m-1) := by
      rw [←pow_succ']; congr 1; omega
    have hstep : centralW q x m=x*(x^(m-1)*leftPhase q x m) := by
      dsimp [centralW]; rw [hpow]; ring
    have hb := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hl)) hx0.le
    have hqbound := mul_le_mul_of_nonneg_right hxq hW.le
    have hlo : WTarget q≤PronicCentralWords.T q x m := by
      rw [(central_coordinates q x m).1,hstep]
      dsimp [WTarget]
      linarith
    have hhi : PronicCentralWords.T q x m≤0 := by
      rw [(central_coordinates q x m).1,hstep]
      have hn : 0≤x*(x^(m-1)*leftPhase q x m) := by positivity
      linarith
    by_cases hh : PronicCentralWords.T q x m≤-1/2
    · exact Or.inr (Or.inl ⟨hlo,hh⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨le_of_lt (lt_of_not_ge hh),hhi⟩))

end ArithmeticTopology.PronicPhasePartition
#print axioms ArithmeticTopology.PronicPhasePartition.central_coordinates
#print axioms ArithmeticTopology.PronicPhasePartition.high_alternatives
