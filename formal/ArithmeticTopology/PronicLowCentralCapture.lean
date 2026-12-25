import ArithmeticTopology.PronicCentralCellModel
import ArithmeticTopology.PronicShortSuffix
import ArithmeticTopology.PronicSmallPLimitBound
import ArithmeticTopology.PronicCoarsePError
import ArithmeticTopology.PronicSmallRError
import ArithmeticTopology.PronicWideSmallRError
import ArithmeticTopology.PronicRLimitBound
import ArithmeticTopology.PronicOuterCapture

noncomputable section
namespace ArithmeticTopology.PronicLowCentralCapture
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

theorem P_cell_interior {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q)
    (hxl : (q:ℝ)-1/2≤x) (hm : 4≤m)
    (hTl : -(1:ℝ)/2≤T q x m) (hTr : T q x m≤0)
    (eta : ℝ) (ds : List ℤ) (hlen : ds.length≤3) (hadm : ∀d∈ds,|d|≤h q)
    (hAllowance : (120+3*(m:ℝ))/(2*((q:ℝ)-1/2)^(m-1))≤eta)
    (hi : Inside q (PronicCentralCells.P q (ds.map (fun d => (d:ℝ))) eta) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  obtain ⟨_,hA,hd,_⟩ := PronicHalfWindow.phase_bounds (by linarith : 1≤x) (by omega : 1≤m) hTl hTr
  have hxq : x≤(q:ℝ) := by linarith
  let D := 1/(2*((q:ℝ)-1/2)^(m-1))
  let E := (2+(m:ℝ)/5)/(2*((q:ℝ)-1/2)^(m-1))
  have hD0 : 0≤D := by dsimp [D]; positivity
  have hdD := PronicHalfWindow.parameter_bound hρ hxl hd.le hA
  have hxD : |x-(q:ℝ)|≤D := by rw [abs_of_nonpos (by linarith : x-(q:ℝ)≤0)]; simpa [D] using hdD
  have he0 := PronicCoarsePError.actual_scale_error hq hxl (by omega : 2≤m) hTl hTr
  have hc0 := PronicSmallPLimitBound.limit_trace_bound hq hTl hTr
  have he := PronicShortSuffix.three_suffix_error ds (by linarith : (1:ℝ)≤q)
    (by linarith) hxq hxD he0 hc0 hlen (digits_real_bound (by omega) hadm)
  have hsuff : TraceError ((q:ℝ)^ds.length*(15*E+90*D))
      (run x (1,1) (U q m m++ds)) (run q (PronicPError.limitP q (T q x m)) ds) := by
    simpa only [run_append] using he
  let c := PronicCentralCells.P (q:ℝ) (ds.map (fun d => (d:ℝ))) eta
  have hp := evolve_parameters (q:ℝ) (ds.map (fun d => (d:ℝ))) (baseP q eta)
  have hslope : c.slope=(q:ℝ)^ds.length*((q:ℝ)/((q:ℝ)-1)) := by simpa [c,PronicCentralCells.P,baseP] using hp.1
  have heta : c.eta=eta := by simpa [c,PronicCentralCells.P] using hp.2
  have hetanon : 0≤eta := le_trans (by positivity) hAllowance
  have hratio : 1≤(q:ℝ)/((q:ℝ)-1) := (le_div_iff₀ ha).mpr (by linarith)
  have hEeta : 15*E+90*D≤eta := by
    convert hAllowance using 1; dsimp [E,D]; ring
  have hE : (q:ℝ)^ds.length*(15*E+90*D)≤c.slope*c.eta := by
    rw [hslope,heta]
    have hb := mul_le_mul_of_nonneg_right hratio hetanon
    have ht : 15*E+90*D≤((q:ℝ)/((q:ℝ)-1))*eta := hEeta.trans (by simpa using hb)
    calc
      _ ≤ (q:ℝ)^ds.length*(((q:ℝ)/((q:ℝ)-1))*eta) := mul_le_mul_of_nonneg_left ht (pow_nonneg hq0.le _)
      _ = _ := by ring
  have hc := evolve_coordinates (q:ℝ) (T q x m) ds (PronicPError.limitP q (T q x m))
    (baseP q eta)
    (baseP_coordinates q (T q x m) eta ha.ne').1
    (baseP_coordinates q (T q x m) eta ha.ne').2
  apply capture (by omega) (by linarith) hxq (U q m m++ds) ?_
    (run q (PronicPError.limitP q (T q x m)) ds) c ?_ hi hE hsuff hc.1 hc.2
  · intro d hd'
    rcases List.mem_append.mp hd' with hd'|hd'
    · exact U_admissible (by omega) m m d hd'
    · exact hadm d hd'
  · rw [hslope]
    positivity

theorem Phi_cell_interior {q k : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q)
    (hk0 : 0≤k) (hkq : 4*k≤q) (hxl : (q:ℝ)-1/2≤x)
    (hm : 4≤m)
    (hTl : -(1:ℝ)/2≤T q x m) (hTr : T q x m≤0)
    (eta : ℝ) (ds : List ℤ) (hlen : ds.length≤2) (hadm : ∀d∈ds,|d|≤h q)
    (hAllowance : (5*(m:ℝ)+38)/(2*((q:ℝ)-1/2)^(m-1))≤(q:ℝ)*eta)
    (hi : Inside q (Phi q k (ds.map (fun d => (d:ℝ))) eta) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  have hkR : (0:ℝ)≤k := by exact_mod_cast hk0
  have hkqR : (k:ℝ)≤(q:ℝ)/4 := by
    have hh : 4*(k:ℝ)≤q := by exact_mod_cast hkq
    linarith
  have hkh : k≤h q := by dsimp [h]; nlinarith only [hq,hkq,hk0]
  obtain ⟨_,hA,hd,_⟩ := PronicHalfWindow.phase_bounds (by linarith : 1≤x) (by omega : 1≤m) hTl hTr
  have hxq : x≤(q:ℝ) := by linarith
  let D := 1/(2*((q:ℝ)-1/2)^(m-1))
  let E := ((m:ℝ)+3)/(2*((q:ℝ)-1/2)^(m-1))
  have hdD := PronicHalfWindow.parameter_bound hρ hxl hd.le hA
  have hxD : |x-(q:ℝ)|≤D := by rw [abs_of_nonpos (by linarith : x-(q:ℝ)≤0)]; simpa [D] using hdD
  have he0 := PronicSmallRError.actual_scale_error hq hxl hm (ell:=0) (Or.inl rfl) (by linarith) hTr
  have he1 := translate_error (k:=(k:ℝ)) he0
  rw [←actual_translation q x m 0 k (by omega)] at he1
  have hc0 := PronicRLimitBound.shifted_limit_trace_bound (by omega : 4≤q) (ell:=0) (Or.inl rfl)
    (by linarith : -(2:ℝ)/3≤T q x m) hTr hkR hkqR
  have he := PronicShortSuffix.short_suffix_error ds hq0.le (by linarith) hxq hxD
    (by norm_num : (0:ℝ)≤2) he1 hc0 hlen (digits_real_bound (by omega) hadm)
  have hsuff : TraceError ((q:ℝ)^ds.length*(5*E+23*D))
      (run x (1,1) (RWord q m 0 k++ds))
      (run q (translate (k:ℝ) (PronicRError.limitR q 0 (T q x m))) ds) := by
    simpa only [run_append,show 10*(2:ℝ)+3=23 by norm_num] using he
  let c := Phi (q:ℝ) k (ds.map (fun d => (d:ℝ))) eta
  have hp := evolve_parameters (q:ℝ) (ds.map (fun d => (d:ℝ))) (basePhi q k eta)
  have hslope : c.slope=(q:ℝ)^ds.length*((q:ℝ)^2/((q:ℝ)-1)) := by simpa [c,Phi,basePhi] using hp.1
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
    (translate (k:ℝ) (PronicRError.limitR q 0 (T q x m))) (basePhi q k eta)
    (basePhi_coordinates q k (T q x m) eta ha.ne' hq0.ne').1
    (basePhi_coordinates q k (T q x m) eta ha.ne' hq0.ne').2
  apply capture (by omega) (by linarith) hxq (RWord q m 0 k++ds) ?_
    (run q (translate (k:ℝ) (PronicRError.limitR q 0 (T q x m))) ds) c ?_ hi hE hsuff hc.1 hc.2
  · intro d hd'
    rcases List.mem_append.mp hd' with hd'|hd'
    · exact RWord_admissible (by omega) hk0 hkh m 0 d hd'
    · exact hadm d hd'
  · rw [hslope]
    positivity

end ArithmeticTopology.PronicLowCentralCapture
#print axioms ArithmeticTopology.PronicLowCentralCapture.P_cell_interior
#print axioms ArithmeticTopology.PronicLowCentralCapture.Phi_cell_interior
