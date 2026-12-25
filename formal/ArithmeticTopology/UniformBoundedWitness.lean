import ArithmeticTopology.UniformBoundedGeometry
import ArithmeticTopology.BoundedUniformPrefix

/-! Exact real trace realization of the three-digit uniform bounded witness. -/
noncomputable section
namespace ArithmeticTopology.UniformBoundedWitness
open BoundedUniformModel BoundedUniformPrefix

/-- Positive original lens and signed trace margins for the three selected
integer digits produce an actual interior core point at height q²−3. -/
theorem interior_of_trace_guards {q : ℕ} (hq : 22≤q) {v : ℝ}
    (hv0 : -13/16≤v) (hv1 : v≤17/16)
    (hlens : 0<lens q v 0)
    (hVp : 0<V_upper q (residue q) v 0)
    (hVm : 0<V_lower q (residue q) v 0)
    (hSp : 0<S_upper q (residue q) v 0)
    (hSm : 0<S_lower q (residue q) v 0) :
    (X q v 0 : ℂ)∈interior (coreClosure ((q:ℤ)^2-3)) := by
  let h : ℕ := q^2-3
  have hq5 : (5:ℤ)≤q := by omega
  have hsq : 3≤q^2 := by nlinarith
  have hsq4 : 4≤q^2 := by nlinarith
  have hh : 1≤h := by dsimp [h]; omega
  have hcast : (h:ℝ)=(q:ℝ)^2-3 := by dsimp [h]; rw [Nat.cast_sub hsq]; norm_cast
  have hcastZ : (h:ℤ)=(q:ℤ)^2-3 := by dsimp [h]; rw [Nat.cast_sub hsq]; norm_cast
  have had := digits_admissible hq5
  let ds : List {d : ℤ // |d|≤(h:ℤ)} :=
    [⟨2*(q:ℤ),by rw [hcastZ]; exact had.1⟩,⟨-(q:ℤ)^2+q,by rw [hcastZ]; exact had.2.1⟩,
      ⟨thirdDigit q,by rw [hcastZ]; exact had.2.2⟩]
  let x : ℝ := X q v 0
  let s := InvariantOrbits.run
    (fun d : {d : ℤ // |d|≤(h:ℤ)} => InvariantOrbits.realStep x (d.val:ℝ)) ds (1,1)
  have hsV : s.2=V3 q (residue q) v 0 := by
    dsimp [s,ds,InvariantOrbits.run,InvariantOrbits.realStep,V3,S2,V2,S1,V1,b2,R,x]
    rw [thirdDigit_cast]
    push_cast
    ring
  have hsS : x*(s.1+s.2)=S3 q (residue q) v 0 := by
    dsimp [s,ds,InvariantOrbits.run,InvariantOrbits.realStep,S3,V3,S2,V2,S1,V1,b2,R,x]
    rw [thirdDigit_cast]
    push_cast
    ring
  have hx : 1<x := UniformBoundedGeometry.X_gt_one (by exact_mod_cast hq) hv0 hv1 le_rfl
  have hx0 : 0<x := by linarith
  have hN : 2*(h:ℝ)+1=N q := by rw [hcast]; unfold N; ring
  have hR : R q v 0=x^2 := by simp [R,x]
  have hl : x^2+2*x<2*(h:ℝ)+1 := by
    rw [hN]
    dsimp [lens] at hlens
    rw [hR] at hlens
    change 0<N q-x^2-2*x at hlens
    linarith
  have hV : |s.2|≤StripInvariance.tau h x x := by
    unfold StripInvariance.tau
    rw [hN]
    apply (le_div_iff₀ (show 0<2*x^2 by positivity)).mpr
    have hp : 0<N q-2*x-2*x^2*s.2 := by simpa [V_upper,hR,hsV,x] using hVp
    have hm : 0<N q-2*x+2*x^2*s.2 := by simpa [V_lower,hR,hsV,x] using hVm
    rcases le_total 0 s.2 with hs|hs
    · rw [abs_of_nonneg hs]; nlinarith
    · rw [abs_of_nonpos hs]; nlinarith
  have hS : |s.1+s.2|≤StripInvariance.sigma h x := by
    unfold StripInvariance.sigma
    rw [hN]
    apply (le_div_iff₀ (show 0<2*x by positivity)).mpr
    have hp : 0<N q/2-x*(s.1+s.2) := by rw [hsS]; exact hSp
    have hm : 0<N q/2+x*(s.1+s.2) := by rw [hsS]; exact hSm
    rcases le_total 0 (s.1+s.2) with hs|hs
    · rw [abs_of_nonneg hs]; nlinarith
    · rw [abs_of_nonpos hs]; nlinarith
  have he := ParameterPersistence.real_jet_trace_entry_interior_core hx h hh hl ds hV hS
  simpa only [hcastZ] using he

end ArithmeticTopology.UniformBoundedWitness
#print axioms ArithmeticTopology.UniformBoundedWitness.interior_of_trace_guards
