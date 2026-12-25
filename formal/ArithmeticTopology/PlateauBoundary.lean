import ArithmeticTopology.IntegerActivationPlateau

/-! The plateau tip is a boundary attachment, and the remaining real antenna is pure. -/
noncomputable section
open Set Metric
namespace ArithmeticTopology.PlateauBoundary

theorem real_boundary_of_core_bound {h:ℕ} (hh:1≤h) {a x:ℝ} (ha:1<a)
    (hbound:∀y:ℝ,(y:ℂ)∈coreClosure (h:ℤ)→y≤a) (hl:a≤x) (hu:x≤(h:ℝ)+1) :
    (x:ℂ)∈frontier (rootClosure (h:ℤ)) ∧ (a<x→(x:ℂ)∉coreClosure (h:ℤ)) := by
  have hx:1<x := ha.trans_le hl
  have hr:(x:ℂ)∈rootClosure (h:ℤ) :=
    (RealSlice.exterior_real_root_iff hh (by simpa [abs_of_pos (by linarith : 0<x)] using hx)).mpr
      (by simpa [abs_of_pos (by linarith : 0<x)] using hu)
  have hn:(x:ℂ)∉interior (rootClosure (h:ℤ)) := by
    intro hi
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x:ℂ) hi
    have hd:dist (Complex.ofReal (x+ε/2)) (x:ℂ)<ε := by
      rw [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [add_sub_cancel_left,abs_of_pos (by positivity)]
      linarith
    have hc:=GeometricInputs.interior_rootClosure_subset_core (h:ℤ) (hball hd)
    have hb:=hbound (x+ε/2) hc
    linarith
  rw [(show IsClosed (rootClosure (h:ℤ)) from isClosed_closure).frontier_eq]
  exact ⟨⟨hr,hn⟩,fun hax hc=>not_lt_of_ge (hbound x hc) hax⟩

theorem plateau_closed_antenna {q h:ℕ} (hq:3≤q) (hl:q^2+1≤h) (hu:h≤q*(q+1))
    {x:ℝ} (hx:(q:ℝ)+1≤x) (hxu:x≤(h:ℝ)+1) :
    (x:ℂ)∈frontier (rootClosure (h:ℤ)) ∧ ((q:ℝ)+1<x→(x:ℂ)∉coreClosure (h:ℤ)) := by
  have hh:1≤h := by omega
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  exact real_boundary_of_core_bound hh (by linarith)
    (fun y hy=>(IntegerActivationPlateau.greatest_real_core hq hl hu).2 hy) hx hxu

end ArithmeticTopology.PlateauBoundary
#print axioms ArithmeticTopology.PlateauBoundary.real_boundary_of_core_bound
#print axioms ArithmeticTopology.PlateauBoundary.plateau_closed_antenna
