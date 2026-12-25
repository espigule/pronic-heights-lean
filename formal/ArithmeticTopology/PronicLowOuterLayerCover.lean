import ArithmeticTopology.PronicLowOuterCapture
import ArithmeticTopology.PronicOuterLayerCover

/-! Finite geometric overlap chains in the physical phase coordinates. -/
noncomputable section
namespace ArithmeticTopology.PronicLowOuterLayerCover
open PronicOuterWords PronicPhaseNormalization PronicLowOuterThresholds PronicLowOuterCapture
open PronicOuterLayerCover (finite_geometric_cover)

/-- The complete variable-layer region lies in the actual planar core;
only the two explicitly displayed endpoint phase regions remain. -/
theorem variable_region_interior {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q) (hq7 : q≤7)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 11≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hleft : Wlo q≤x^(m-3)*leftPhase q x m)
    (hright : Ulo q≤x^(m-2)*rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq7R : (q:ℝ)≤7 := by exact_mod_cast hq7
  have hx0 : 0<x := by linarith
  obtain ⟨hW,hU⟩ := outer_overlaps hqR hq7R
  obtain ⟨hW0,hU0⟩ := outer_lower_positive hqR
  have hWx : x*Wlo q≤Whi q := by
    have he := mul_le_mul_of_nonneg_right hxq hW0.le
    linarith
  have hUx : x*Ulo q≤Uhi q := by
    have he := mul_le_mul_of_nonneg_right hxq hU0.le
    linarith
  by_cases hfirst : x*leftPhase q x m≤Whi q
  · obtain ⟨j,hj,hlo,hhi⟩ := finite_geometric_cover hx0 (show 1≤m-3 by omega) hWx hleft hfirst
    exact left_layer_interior hq hq7 hx hxq hm (by omega) hs hlo hhi
  · have htransition : rightPhase q x m=x*(1-leftPhase q x m)-1 := by
      dsimp [rightPhase,leftPhase,phase]
      have he : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
      rw [he]
      ring
    have hmiddle := middle_seam hqR hq7R hx0 hxq
    have hstep := mul_lt_mul_of_pos_left (lt_of_not_ge hfirst) hx0
    have hlast : x*rightPhase q x m≤Uhi q := by rw [htransition]; nlinarith
    obtain ⟨j,hj,hlo,hhi⟩ := finite_geometric_cover hx0 (show 1≤m-2 by omega) hUx hright hlast
    exact right_layer_interior hq hq7 hx hxq hm (by omega) hs ht hlo hhi

end ArithmeticTopology.PronicLowOuterLayerCover
#print axioms ArithmeticTopology.PronicLowOuterLayerCover.variable_region_interior
