import ArithmeticTopology.ShortWordIntervals

/-! The six explicit short words leave exactly the two stated compact gaps. -/
noncomputable section
namespace ArithmeticTopology.PronicExteriorPartition
open ShortWordMargins ShortWordIntervals

/-- Every point of the exterior compact window is either captured by an
actual short word or belongs to one of the two exact residual intervals. -/
theorem compact_alternatives {q : ℤ} {x : ℝ} (hq : 4≤q) (hx : 1<x) (hxq : x<(q:ℝ))
    (hl : (q:ℝ)-1/(q:ℝ)≤x) (hr : x≤(q:ℝ)-1/(q:ℝ)^3) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) ∨
      ((q:ℝ)-1/(2*(q:ℝ))-3/(4*(q:ℝ)^3)≤x ∧
        x≤(q:ℝ)-1/(2*(q:ℝ))+3/(4*(q:ℝ)^3)) ∨
      ((q:ℝ)-1/(2*(q:ℝ)^2)-1/(2*(q:ℝ)^3)≤x ∧
        x≤(q:ℝ)-1/(2*(q:ℝ)^2)+1/(3*(q:ℝ)^3)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have hcube : 0≤1/(q:ℝ)^3 := by positivity
  by_cases hA3 : (q:ℝ)-x≤upperA3 q
  · exact Or.inl (interval_A3 hq hx hxq (by dsimp [lowerA3]; linarith) hA3)
  by_cases hJ3 : (q:ℝ)-x≤lowerB3 q
  · right; right
    dsimp [upperA3] at hA3
    dsimp [lowerB3] at hJ3
    constructor <;> linarith
  by_cases hB3 : (q:ℝ)-x≤upperB3 q
  · exact Or.inl (interval_B3 hq hx hxq (le_of_lt (lt_of_not_ge hJ3)) hB3)
  by_cases hA2 : (q:ℝ)-x≤upperA2 q
  · left
    apply interval_A2 hq hx hxq _ hA2
    dsimp [lowerA2,upperB3] at *
    linarith
  by_cases hL3 : (q:ℝ)-x≤upperL3 q
  · exact Or.inl (interval_L3 hq hx hxq (by simpa only [lowerL3,upperA2] using (le_of_lt (lt_of_not_ge hA2))) hL3)
  by_cases hJ2 : (q:ℝ)-x≤lowerU3 q
  · right; left
    dsimp [upperL3] at hL3
    dsimp [lowerU3] at hJ2
    constructor <;> linarith
  by_cases hU3 : (q:ℝ)-x≤upperU3 q
  · exact Or.inl (interval_U3 hq hx hxq (le_of_lt (lt_of_not_ge hJ2)) hU3)
  · left
    apply interval_B2 hq hx hxq
    · simpa only [lowerB2,upperU3] using (le_of_lt (lt_of_not_ge hU3))
    · dsimp [upperB2]
      linarith

end ArithmeticTopology.PronicExteriorPartition
#print axioms ArithmeticTopology.PronicExteriorPartition.compact_alternatives
