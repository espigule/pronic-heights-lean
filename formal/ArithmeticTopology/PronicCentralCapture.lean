import ArithmeticTopology.PronicCentralCellModel
import ArithmeticTopology.PronicShortSuffix
import ArithmeticTopology.PronicPLimitBound
import ArithmeticTopology.PronicRLimitBound
import ArithmeticTopology.PronicOuterCapture

noncomputable section
namespace ArithmeticTopology.PronicCentralCapture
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

theorem P_cell_interior {q : ℤ} {x : ℝ} {m n : ℕ} (hq : 8≤q)
    (hxl : (q:ℝ)-1/2≤x) (hm : 4≤m) (hn : 2≤n) (hnm : n≤m)
    (hTl : -(1:ℝ)/2≤T q x m) (hTr : T q x m≤0)
    (ds : List ℤ) (hlen : ds.length≤2) (hadm : ∀d∈ds,|d|≤h q)
    (hi : Inside q (PronicCentralCells.P q (ds.map (fun d => (d:ℝ))) (etaP q n)) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have ha : 0<(q:ℝ)-1 := by linarith
  have hρ : 0<(q:ℝ)-1/2 := by linarith
  obtain ⟨_,hA,hd,_⟩ := PronicHalfWindow.phase_bounds (by linarith : 1≤x) (by omega : 1≤m) hTl hTr
  have hxq : x≤(q:ℝ) := by linarith
  let D := 1/(2*((q:ℝ)-1/2)^(m-1))
  let E := (1+(m:ℝ)/13)/(2*((q:ℝ)-1/2)^(m-1))
  have hD0 : 0≤D := by dsimp [D]; positivity
  have hdD := PronicHalfWindow.parameter_bound hρ hxl hd.le hA
  have hxD : |x-(q:ℝ)|≤D := by rw [abs_of_nonpos (by linarith : x-(q:ℝ)≤0)]; simpa [D] using hdD
  have he0 := PronicPError.actual_scale_error hq hxl (by omega : 2≤m) hTl hTr
  have hc0 := PronicPLimitBound.limit_trace_bound hq hTl hTr
  have he := PronicShortSuffix.short_suffix_error ds hq0.le (by linarith) hxq hxD
    (by norm_num : (0:ℝ)≤1) he0 (by simpa using hc0) hlen (digits_real_bound (by omega) hadm)
  have hsuff : TraceError ((q:ℝ)^ds.length*(5*E+13*D))
      (run x (1,1) (U q m m++ds)) (run q (PronicPError.limitP q (T q x m)) ds) := by
    simpa only [run_append,one_mul,show 10*(1:ℝ)+3=13 by norm_num] using he
  let c := PronicCentralCells.P (q:ℝ) (ds.map (fun d => (d:ℝ))) (etaP q n)
  have hp := evolve_parameters (q:ℝ) (ds.map (fun d => (d:ℝ))) (baseP q (etaP q n))
  have hslope : c.slope=(q:ℝ)^ds.length*((q:ℝ)/((q:ℝ)-1)) := by simpa [c,PronicCentralCells.P,baseP] using hp.1
  have heta : c.eta=etaP q n := by simpa [c,PronicCentralCells.P] using hp.2
  have hetanon : 0≤etaP (q:ℝ) n := by
    have hb : 0<2*(q:ℝ)-1 := by linarith
    unfold etaP depthScale
    positivity
  have hratio : 1≤(q:ℝ)/((q:ℝ)-1) := (le_div_iff₀ ha).mpr (by linarith)
  have hEeta : 5*E+13*D≤etaP (q:ℝ) n := by
    have hb := P_allowance_decreases (by linarith : (4:ℝ)≤q) hn hnm
    convert hb using 1; dsimp [E,D]; ring
  have hE : (q:ℝ)^ds.length*(5*E+13*D)≤c.slope*c.eta := by
    rw [hslope,heta]
    have hb := mul_le_mul_of_nonneg_right hratio hetanon
    have ht : 5*E+13*D≤((q:ℝ)/((q:ℝ)-1))*etaP q n := hEeta.trans (by simpa using hb)
    calc
      _ ≤ (q:ℝ)^ds.length*(((q:ℝ)/((q:ℝ)-1))*etaP q n) := mul_le_mul_of_nonneg_left ht (pow_nonneg hq0.le _)
      _ = _ := by ring
  have hc := evolve_coordinates (q:ℝ) (T q x m) ds (PronicPError.limitP q (T q x m))
    (baseP q (etaP q n))
    (baseP_coordinates q (T q x m) (etaP q n) ha.ne').1
    (baseP_coordinates q (T q x m) (etaP q n) ha.ne').2
  apply capture (by omega) (by linarith) hxq (U q m m++ds) ?_
    (run q (PronicPError.limitP q (T q x m)) ds) c ?_ hi hE hsuff hc.1 hc.2
  · intro d hd'
    rcases List.mem_append.mp hd' with hd'|hd'
    · exact U_admissible (by omega) m m d hd'
    · exact hadm d hd'
  · rw [hslope]
    positivity

theorem Phi_cell_interior {q k : ℤ} {x : ℝ} {m n : ℕ} (hq : 8≤q)
    (hk0 : 0≤k) (hkq : 4*k≤q) (hxl : (q:ℝ)-1/2≤x)
    (hm : 4≤m) (hn : 2≤n) (hnm : n≤m)
    (hTl : -(1:ℝ)/2≤T q x m) (hTr : T q x m≤0)
    (ds : List ℤ) (hlen : ds.length≤2) (hadm : ∀d∈ds,|d|≤h q)
    (hi : Inside q (Phi q k (ds.map (fun d => (d:ℝ))) (etaPhi q n)) (T q x m)) :
    (x:ℂ)∈interior (coreClosure (q*(q-1))) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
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
  let E := (m:ℝ)/(2*((q:ℝ)-1/2)^(m-1))
  have hdD := PronicHalfWindow.parameter_bound hρ hxl hd.le hA
  have hxD : |x-(q:ℝ)|≤D := by rw [abs_of_nonpos (by linarith : x-(q:ℝ)≤0)]; simpa [D] using hdD
  have he0 := PronicRError.actual_scale_error hq hxl hm (ell:=0) (Or.inl rfl) (by linarith) hTr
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
  let c := Phi (q:ℝ) k (ds.map (fun d => (d:ℝ))) (etaPhi q n)
  have hp := evolve_parameters (q:ℝ) (ds.map (fun d => (d:ℝ))) (basePhi q k (etaPhi q n))
  have hslope : c.slope=(q:ℝ)^ds.length*((q:ℝ)^2/((q:ℝ)-1)) := by simpa [c,Phi,basePhi] using hp.1
  have heta : c.eta=etaPhi q n := by simpa [c,Phi] using hp.2
  have hetanon : 0≤etaPhi (q:ℝ) n := by
    have hb : 0<2*(q:ℝ)-1 := by linarith
    unfold etaPhi depthScale
    positivity
  have hratio : (q:ℝ)≤(q:ℝ)^2/((q:ℝ)-1) := (le_div_iff₀ ha).mpr (by nlinarith only [hq0])
  have hEeta : 5*E+23*D≤(q:ℝ)*etaPhi q n := by
    have hb := Phi_allowance_decreases (by linarith : (4:ℝ)≤q) hn hnm
    convert hb using 1; dsimp [E,D]; ring
  have hE : (q:ℝ)^ds.length*(5*E+23*D)≤c.slope*c.eta := by
    rw [hslope,heta]
    have hb := mul_le_mul_of_nonneg_right hratio hetanon
    have ht := hEeta.trans hb
    calc
      _ ≤ (q:ℝ)^ds.length*(((q:ℝ)^2/((q:ℝ)-1))*etaPhi q n) := mul_le_mul_of_nonneg_left ht (pow_nonneg hq0.le _)
      _ = _ := by ring
  have hc := evolve_coordinates (q:ℝ) (T q x m) ds
    (translate (k:ℝ) (PronicRError.limitR q 0 (T q x m))) (basePhi q k (etaPhi q n))
    (basePhi_coordinates q k (T q x m) (etaPhi q n) ha.ne' hq0.ne').1
    (basePhi_coordinates q k (T q x m) (etaPhi q n) ha.ne' hq0.ne').2
  apply capture (by omega) (by linarith) hxq (RWord q m 0 k++ds) ?_
    (run q (translate (k:ℝ) (PronicRError.limitR q 0 (T q x m))) ds) c ?_ hi hE hsuff hc.1 hc.2
  · intro d hd'
    rcases List.mem_append.mp hd' with hd'|hd'
    · exact RWord_admissible (by omega) hk0 hkh m 0 d hd'
    · exact hadm d hd'
  · rw [hslope]
    positivity

end ArithmeticTopology.PronicCentralCapture
#print axioms ArithmeticTopology.PronicCentralCapture.P_cell_interior
#print axioms ArithmeticTopology.PronicCentralCapture.Phi_cell_interior
