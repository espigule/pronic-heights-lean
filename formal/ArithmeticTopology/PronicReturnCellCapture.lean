import ArithmeticTopology.PronicWideSmallRError
import ArithmeticTopology.PronicFixedCells
import ArithmeticTopology.PronicOuterCapture
import ArithmeticTopology.PronicTranslatedWords

noncomputable section
namespace ArithmeticTopology.PronicReturnCellCapture
open CentralWords PronicCentralWords PronicParabolicWords PronicRError
open PronicFixedCells PronicTranslatedWords PronicSuffixStability

theorem RCell_coordinates (q : ℤ) (ell : ℕ) (T eta : ℝ)
    (hq : (q:ℝ)-1≠0) (hq0 : (q:ℝ)≠0) :
    (limitR q ell T).2=(RCell q ell eta).v-(RCell q ell eta).slope*T ∧
    (limitR q ell T).1+(limitR q ell T).2=(RCell q ell eta).s-(RCell q ell eta).slope*T := by
  dsimp only [limitR,RCell,g]
  simp only [h,Int.cast_mul,Int.cast_sub,Int.cast_one,pow_succ]
  constructor <;> field_simp [hq,hq0,pow_ne_zero ell hq0] <;> ring

private theorem capture {q : ℤ} {x E eta : ℝ} {m ell : ℕ}
    (hq : 4≤q) (hxl : (q:ℝ)-1/2≤x) (hm : 4≤m) (hell : ell=0 ∨ ell=1)
    (hTl : -(2:ℝ)/3≤T q x m) (hTr : T q x m≤0)
    (he : TraceError E (run x (1,1) (RBase q m ell)) (limitR q ell (T q x m)))
    (hAllowance : E≤(q:ℝ)*eta) (hi : Inside q (RCell q ell eta) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  obtain ⟨_,_,hd,_⟩ := PronicReturnWindow.phase_bounds (by linarith : 1≤x) (by omega : 1≤m) hTl hTr
  have hxq : x≤(q:ℝ) := by linarith
  have hE0 : 0≤E := (abs_nonneg _).trans he.1
  have heta : 0≤eta := nonneg_of_mul_nonneg_right (hE0.trans hAllowance) hq0
  have hslope : 0<(RCell (q:ℝ) ell eta).slope := by dsimp [RCell]; positivity
  have hratio : (q:ℝ)≤(RCell (q:ℝ) ell eta).slope := by
    change (q:ℝ)≤(q:ℝ)^2/((q:ℝ)-1)
    apply (le_div_iff₀ ha).mpr
    nlinarith only [hq0]
  have hEc : E≤(RCell (q:ℝ) ell eta).slope*(RCell (q:ℝ) ell eta).eta :=
    hAllowance.trans (mul_le_mul_of_nonneg_right hratio heta)
  have hc := RCell_coordinates q ell (T q x m) eta ha.ne' hq0.ne'
  have hv := he.1
  have hs := he.2
  rw [hc.1] at hv
  rw [hc.2] at hs
  obtain ⟨hV,hS⟩ := inside_trace_bounds hslope hi hEc hv hs
  have hmell : ell+3≤m := by rcases hell with rfl|rfl <;> omega
  have hrun : run x (1,1) (RWord q m ell 0)=run x (1,1) (RBase q m ell) := by
    rw [actual_translation q x m ell 0 hmell]
    simp [translate]
  apply PronicOuterCapture.limiting_trace_interior hq (by linarith) hxq
    (RWord q m ell 0) (RWord_admissible (by omega) (by omega) (by dsimp [h]; nlinarith) m ell)
  · rw [hrun]; exact hV.le
  · rw [hrun]; exact hS.le

theorem large_cell_interior {q : ℤ} {x eta : ℝ} {m ell : ℕ}
    (hq : 8≤q) (hxl : (q:ℝ)-1/2≤x) (hm : 4≤m) (hell : ell=0 ∨ ell=1)
    (hTl : -(2:ℝ)/3≤T q x m) (hTr : T q x m≤0)
    (hAllowance : (m:ℝ)/(2*((q:ℝ)-1/2)^(m-1))≤(q:ℝ)*eta)
    (hi : Inside q (RCell q ell eta) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  exact capture (by omega) hxl hm hell hTl hTr
    (PronicRError.actual_scale_error hq hxl hm hell hTl hTr) hAllowance hi

theorem small_cell_interior {q : ℤ} {x eta : ℝ} {m ell : ℕ}
    (hq : 4≤q) (hxl : (q:ℝ)-1/2≤x) (hm : 4≤m) (hell : ell=0 ∨ ell=1)
    (hTl : -(2:ℝ)/3≤T q x m) (hTr : T q x m≤0)
    (hAllowance : (2*(m:ℝ)+8)/(2*((q:ℝ)-1/2)^(m-1))≤(q:ℝ)*eta)
    (hi : Inside q (RCell q ell eta) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  exact capture hq hxl hm hell hTl hTr
    (PronicWideSmallRError.actual_scale_error hq hxl hm hell hTl hTr) hAllowance hi

end ArithmeticTopology.PronicReturnCellCapture
#print axioms ArithmeticTopology.PronicReturnCellCapture.RCell_coordinates
#print axioms ArithmeticTopology.PronicReturnCellCapture.large_cell_interior
#print axioms ArithmeticTopology.PronicReturnCellCapture.small_cell_interior
