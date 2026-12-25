import ArithmeticTopology.PronicOuterCapture

/-! Finite geometric overlap chains in the physical phase coordinates. -/
noncomputable section
namespace ArithmeticTopology.PronicOuterLayerCover
open PronicOuterWords PronicPhaseNormalization PronicOuterThresholds PronicOuterCapture

/-- A least crossing selects an actual member of a finite geometric chain. -/
theorem finite_geometric_cover {x L H s : ℝ} {N : ℕ} (hx : 0<x)
    (hN : 1≤N) (hoverlap : x*L≤H) (hl : L≤x^N*s) (hu : x*s≤H) :
    ∃j : ℕ, j<N ∧ L≤x^(j+1)*s ∧ x^(j+1)*s≤H := by
  have hex : ∃j : ℕ,L≤x^(j+1)*s := by
    refine ⟨N-1,?_⟩
    simpa only [Nat.sub_add_cancel hN] using hl
  let j := Nat.find hex
  have hj : L≤x^(j+1)*s := Nat.find_spec hex
  have hjN : j≤N-1 := Nat.find_min' hex (by simpa only [Nat.sub_add_cancel hN] using hl)
  refine ⟨j,by omega,hj,?_⟩
  by_cases hj0 : j=0
  · simpa [hj0] using hu
  · have hjpos : 0<j := Nat.pos_of_ne_zero hj0
    have hprev : x^j*s<L := by
      have h := lt_of_not_ge (Nat.find_min hex (show j-1<j by omega))
      simpa only [Nat.sub_add_cancel (show 1≤j by omega)] using h
    have he := mul_lt_mul_of_pos_left hprev hx
    have hstep : x^(j+1)*s=x*(x^j*s) := by rw [pow_succ]; ring
    rw [hstep]
    exact le_trans he.le hoverlap

/-- The complete variable-layer region lies in the actual planar core;
only the two explicitly displayed endpoint phase regions remain. -/
theorem variable_region_interior {q : ℤ} {x : ℝ} {m : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 4≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hleft : Wlo q≤x^(m-1)*leftPhase q x m)
    (hright : Ulo q≤x^m*rightPhase q x m) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  have hx0 : 0<x := by linarith
  obtain ⟨hW,hU⟩ := outer_overlaps hqR
  obtain ⟨hW0,hU0⟩ := outer_lower_positive hqR
  have hWx : x*Wlo q≤Whi q := by
    have he := mul_le_mul_of_nonneg_right hxq hW0.le
    linarith
  have hUx : x*Ulo q≤Uhi q := by
    have he := mul_le_mul_of_nonneg_right hxq hU0.le
    linarith
  by_cases hfirst : x*leftPhase q x m≤Whi q
  · obtain ⟨j,hj,hlo,hhi⟩ := finite_geometric_cover hx0 (show 1≤m-1 by omega) hWx hleft hfirst
    exact left_layer_interior hq hx hxq hm (by omega) hs hlo hhi
  · have htransition : rightPhase q x m=x*(1-leftPhase q x m)-1 := by
      dsimp [rightPhase,leftPhase,phase]
      have he : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
      rw [he]
      ring
    have hmiddle := middle_seam hqR hx0 hxq
    have hstep := mul_lt_mul_of_pos_left (lt_of_not_ge hfirst) hx0
    have hlast : x*rightPhase q x m≤Uhi q := by rw [htransition]; nlinarith
    obtain ⟨j,hj,hlo,hhi⟩ := finite_geometric_cover hx0 (show 1≤m by omega) hUx hright hlast
    exact right_layer_interior hq hx hxq hm (by omega) hs ht hlo hhi

end ArithmeticTopology.PronicOuterLayerCover
#print axioms ArithmeticTopology.PronicOuterLayerCover.finite_geometric_cover
#print axioms ArithmeticTopology.PronicOuterLayerCover.variable_region_interior
