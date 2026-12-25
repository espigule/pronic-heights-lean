import ArithmeticTopology.PronicPhasePartition
import ArithmeticTopology.PronicLowOuterLayerCover

/-! The low-height variable layers leave one finite central chain on each
side, with the exact cubic phase cutoffs. -/
noncomputable section
namespace ArithmeticTopology.PronicLowPhasePartition
open PronicOuterWords PronicFixedCoordinates PronicLowOuterThresholds

/-- All selected low-height bands reduce to actual variable capture or
one of two explicit finite-chain ranges, with no missing scale. -/
theorem alternatives {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q) (hq7 : q≤7)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) ∨
    (-(q:ℝ)^3*Wlo q≤PronicCentralWords.T q x m ∧ PronicCentralWords.T q x m≤0) ∨
    (0≤centralU q x m ∧ centralU q x m≤(q:ℝ)^3*Ulo q) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  have hxc : x^3≤(q:ℝ)^3 := by gcongr
  obtain ⟨hW,hU⟩ := PronicLowOuterThresholds.outer_lower_positive hqR
  by_cases hl : Wlo q≤x^(m-3)*leftPhase q x m
  · by_cases hr : Ulo q≤x^(m-2)*rightPhase q x m
    · exact Or.inl (PronicLowOuterLayerCover.variable_region_interior hq hq7 hx hxq hm hs ht hl hr)
    · right; right
      have hpow : x^(m+1)=x^3*x^(m-2) := by rw [←pow_add]; congr 1; omega
      have hstep : centralU q x m=x^3*(x^(m-2)*rightPhase q x m) := by
        dsimp [centralU]; rw [hpow]; ring
      have hb := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hr)) (pow_nonneg hx0.le 3)
      have hqbound := mul_le_mul_of_nonneg_right hxc hU.le
      rw [hstep]
      exact ⟨by positivity,by linarith⟩
  · have hpow : x^m=x^3*x^(m-3) := by rw [←pow_add]; congr 1; omega
    have hstep : centralW q x m=x^3*(x^(m-3)*leftPhase q x m) := by
      dsimp [centralW]; rw [hpow]; ring
    have hb := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hl)) (pow_nonneg hx0.le 3)
    have hqbound := mul_le_mul_of_nonneg_right hxc hW.le
    right; left
    rw [(PronicPhasePartition.central_coordinates q x m).1,hstep]
    constructor
    · linarith
    · have hn : 0≤x^3*(x^(m-3)*leftPhase q x m) := by positivity
      linarith

end ArithmeticTopology.PronicLowPhasePartition
#print axioms ArithmeticTopology.PronicLowPhasePartition.alternatives
