import ArithmeticTopology.PronicLowCentralCapture
import ArithmeticTopology.PronicReturnCellCapture
import ArithmeticTopology.LowQGuardCells

/-! Actual low-height returning words with short suffixes on the wider
return window, including the ell=1 branch. -/
noncomputable section
namespace ArithmeticTopology.PronicLowReturnSuffix
open CentralWords PronicParabolicWords PronicCentralWords PronicSuffixStability
open PronicCentralCells PronicCentralCellModel PronicFixedCells PronicTranslatedWords
set_option maxHeartbeats 1000000

private theorem digits_real_bound {q : ℤ} (hq : 4≤q) {ds : List ℤ}
    (hd : ∀d∈ds,|d|≤h q) : ∀d∈ds,|(d:ℝ)|≤(q:ℝ)^2 := by
  intro d hm
  have hb := hd d hm
  have hh : |(d:ℝ)|≤(q:ℝ)*((q:ℝ)-1) := by exact_mod_cast hb
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  nlinarith only [hh,hqR]

private theorem capture {q : ℤ} {x T E : ℝ} (hq : 4≤q) (hx : 1<x) (hxq : x≤q)
    (word : List ℤ) (hadm : ∀d∈word,|d|≤h q) (t : ℝ×ℝ) (c : Cell)
    (hslope : 0<c.slope) (hi : Inside q c T) (hE : E≤c.slope*c.eta)
    (he : TraceError E (run x (1,1) word) t)
    (hcV : t.2=c.v-c.slope*T) (hcS : t.1+t.2=c.s-c.slope*T) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hv := he.1
  have hs := he.2
  rw [hcV] at hv
  rw [hcS] at hs
  obtain ⟨hbV,hbS⟩ := inside_trace_bounds hslope hi hE hv hs
  exact PronicOuterCapture.limiting_trace_interior hq hx hxq word hadm hbV.le hbS.le

theorem cell_interior {q : ℤ} {x : ℝ} {m ell : ℕ} (hq : 4≤q)
    (hell : ell=0 ∨ ell=1) (hxl : (q:ℝ)-1/2≤x)
    (hm : 4≤m)
    (hTl : -(2:ℝ)/3≤T q x m) (hTr : T q x m≤0)
    (eta : ℝ) (ds : List ℤ) (hlen : ds.length≤2) (hadm : ∀d∈ds,|d|≤h q)
    (hAllowance : (10*(m:ℝ)+63)/(2*((q:ℝ)-1/2)^(m-1))≤(q:ℝ)*eta)
    (hi : Inside q (LowQGuardCells.R q ell 0 (ds.map (fun d => (d:ℝ))) eta) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  obtain ⟨_,hA,hd,_⟩ := PronicReturnWindow.phase_bounds (by linarith : 1≤x) (by omega : 1≤m) hTl hTr
  have hxq : x≤(q:ℝ) := by linarith
  let D := 1/(2*((q:ℝ)-1/2)^(m-1))
  let E := (2*(m:ℝ)+8)/(2*((q:ℝ)-1/2)^(m-1))
  have hdD := PronicHalfWindow.parameter_bound hρ hxl hd.le hA
  have hxD : |x-(q:ℝ)|≤D := by rw [abs_of_nonpos (by linarith : x-(q:ℝ)≤0)]; simpa [D] using hdD
  have he0 := PronicWideSmallRError.actual_scale_error hq hxl hm hell hTl hTr
  have hrun : run x (1,1) (RWord q m ell 0)=run x (1,1) (RBase q m ell) := by
    rw [actual_translation q x m ell 0 (by rcases hell with rfl|rfl <;> omega)]
    simp [translate]
  have he1 : TraceError E (run x (1,1) (RWord q m ell 0))
      (PronicRError.limitR q ell (T q x m)) := by rw [hrun]; exact he0
  have hc0 : TraceBound (2*(q:ℝ)) (PronicRError.limitR q ell (T q x m)) := by
    simpa [translate] using PronicRLimitBound.shifted_limit_trace_bound hq hell hTl hTr
      (by norm_num : (0:ℝ)≤0) (by linarith : (0:ℝ)≤(q:ℝ)/4)
  have he := PronicShortSuffix.short_suffix_error ds hq0.le (by linarith) hxq hxD
    (by norm_num : (0:ℝ)≤2) he1 hc0 hlen (digits_real_bound (by omega) hadm)
  have hsuff : TraceError ((q:ℝ)^ds.length*(5*E+23*D))
      (run x (1,1) (RWord q m ell 0++ds))
      (run q (PronicRError.limitR q ell (T q x m)) ds) := by
    simpa only [run_append,show 10*(2:ℝ)+3=23 by norm_num] using he
  let c := evolve (q:ℝ) (ds.map (fun d => (d:ℝ))) (RCell q ell eta)
  have hp := evolve_parameters (q:ℝ) (ds.map (fun d => (d:ℝ))) (RCell q ell eta)
  have hslope : c.slope=(q:ℝ)^ds.length*((q:ℝ)^2/((q:ℝ)-1)) := by simpa [c,RCell] using hp.1
  have heta : c.eta=eta := by simpa [c,Phi] using hp.2
  have hetanon : 0≤eta := by
    have hp : 0≤(q:ℝ)*eta := le_trans (by positivity) hAllowance
    exact nonneg_of_mul_nonneg_right hp hq0
  have hratio : (q:ℝ)≤(q:ℝ)^2/((q:ℝ)-1) := (le_div_iff₀ ha).mpr (by nlinarith only [hq0])
  have hEeta : 5*E+23*D≤(q:ℝ)*eta := by
    convert hAllowance using 1; dsimp [E,D]; ring
  have hE : (q:ℝ)^ds.length*(5*E+23*D)≤c.slope*c.eta := by
    rw [hslope,heta]
    have hb := mul_le_mul_of_nonneg_right hratio hetanon
    have ht := hEeta.trans hb
    calc
      _ ≤ (q:ℝ)^ds.length*(((q:ℝ)^2/((q:ℝ)-1))*eta) := mul_le_mul_of_nonneg_left ht (pow_nonneg hq0.le _)
      _ = _ := by ring
  have hc := evolve_coordinates (q:ℝ) (T q x m) ds
    (PronicRError.limitR q ell (T q x m)) (RCell q ell eta)
    (PronicReturnCellCapture.RCell_coordinates q ell (T q x m) eta ha.ne' hq0.ne').1
    (PronicReturnCellCapture.RCell_coordinates q ell (T q x m) eta ha.ne' hq0.ne').2
  have hi' : Inside q c (T q x m) := by
    simpa only [c,LowQGuardCells.R,RCell,add_zero,zero_mul,mul_zero] using hi
  apply capture (by omega) (by linarith) hxq (RWord q m ell 0++ds) ?_
    (run q (PronicRError.limitR q ell (T q x m)) ds) c ?_ hi' hE hsuff hc.1 hc.2
  · intro d hd'
    rcases List.mem_append.mp hd' with hd'|hd'
    · exact RWord_admissible (by omega) (by omega) (by dsimp [h]; nlinarith) m ell d hd'
    · exact hadm d hd'
  · rw [hslope]
    positivity

/-- The archived allowance at depth eleven dominates all later actual
return errors, including both suffix digits. -/
theorem allowance {q : ℝ} {m : ℕ} (hq : 4≤q) (hm : 11≤m) :
    (10*(m:ℝ)+63)/(2*(q-1/2)^(m-1))≤204/(2*(q-1/2)^10) := by
  have hh := PronicScaleComparison.affine_depth_bound (ρ:=q-1/2) (A:=63) (B:=10)
    (by linarith) (by norm_num) (by norm_num) (k:=11) (by omega) hm
  norm_num at hh
  calc
    _ = (63+10*(m:ℝ))/(2*(q-1/2)^(m-1)) := by ring
    _ ≤ 173/(2*(q-1/2)^10) := hh
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)

end ArithmeticTopology.PronicLowReturnSuffix
#print axioms ArithmeticTopology.PronicLowReturnSuffix.cell_interior
#print axioms ArithmeticTopology.PronicLowReturnSuffix.allowance
