import ArithmeticTopology.PronicCoarseEstimates
import ArithmeticTopology.PronicPError
import ArithmeticTopology.PronicCentralWords
import ArithmeticTopology.PronicHalfWindow
import ArithmeticTopology.PronicSuffixStability

/-! The central P-state has a uniform actual finite-scale error bound. -/
noncomputable section
namespace ArithmeticTopology.PronicCoarsePError
open PronicPError
open CentralWords PronicParabolicWords PronicPhaseNormalization
open PronicCentralWords PronicSuffixStability

private theorem error_identities (q : ℤ) (x : ℝ) (m : ℕ)
    (hq : (q:ℝ)-1≠0) (hx : x-1≠0) :
    let δ := (q:ℝ)-x;
    let η := 1/2-phase q x m;
    let C := ((q:ℝ)-2+1/(4*((q:ℝ)-1)))/(x-1);
    let J := C*(1/((q:ℝ)-1)+1/(x-1))-T q x m/(((q:ℝ)-1)*(x-1));
    let t := x*η/(x-1);
    (PState q x m).1-(limitP q (T q x m)).1 = -δ*C+t*η ∧
    (PState q x m).2-(limitP q (T q x m)).2 = δ*J+t-t^2+(m:ℝ)*δ*T q x m/(x-1) := by
  dsimp only [PState,limitP,PronicCentralWords.delta]
  simp only [b,Int.cast_mul,Int.cast_sub,Int.cast_ofNat]
  constructor <;> field_simp [hq,hx] <;> ring

private theorem trace_error_of_bounds {s t : ℝ×ℝ} {δ M : ℝ}
    (hd : 0≤δ) (hm : 0≤M)
    (hp0 : -δ≤s.1-t.1) (hp1 : s.1-t.1≤0)
    (hv0 : -M*δ/5≤s.2-t.2) (hv1 : s.2-t.2≤2*δ) :
    TraceError ((2+M/5)*δ) s t := by
  have hmd : 0≤M*δ := mul_nonneg hm hd
  constructor <;> apply abs_le.mpr <;> constructor
  · nlinarith only [hd,hv0]
  · nlinarith only [hmd,hv1]
  · nlinarith only [hd,hp0,hv0]
  · nlinarith only [hmd,hp1,hv1]

theorem actual_error {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q)
    (hxl : (q:ℝ)-1/2≤x) (hm : 2≤m)
    (hTl : -(1:ℝ)/2≤T q x m) (hTr : T q x m≤0) :
    TraceError ((2+(m:ℝ)/5)*((q:ℝ)-x))
      (run x (1,1) (U q m m)) (limitP q (T q x m)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hx1 : 1≤x := by linarith
  have hx : x-1≠0 := by linarith
  have hq1 : (q:ℝ)-1≠0 := by linarith
  obtain ⟨ha0,ha1,hd,he⟩ := PronicHalfWindow.phase_bounds hx1 (by omega : 1≤m) hTl hTr
  have hs := PronicCoarseEstimates.scalar_errors
    (a:=(q:ℝ)-1) (r:=x-1) (η:=1/2-phase q x m)
    (T:=T q x m) (m:=(m:ℝ))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by nlinarith only [he]) hTl hTr (Nat.cast_nonneg m)
  have hi := error_identities q x m hq1 hx
  dsimp only at hs hi
  have ed : ((q:ℝ)-1)-(x-1)=(q:ℝ)-x := by ring
  have ex : x-1+1=x := by ring
  have ea : (q:ℝ)-1-1=(q:ℝ)-2 := by ring
  rw [ed,ex,ea] at hs
  rw [P_formula q x hx m hm]
  apply trace_error_of_bounds hd.le (Nat.cast_nonneg m)
  · rw [hi.1]; exact hs.1
  · rw [hi.1]; exact hs.2.1
  · rw [hi.2]; exact hs.2.2.1
  · rw [hi.2]; exact hs.2.2.2

/-- The displacement bound is deduced from the physical phase, so this
estimate has no assumed small-error hypothesis. -/
theorem actual_scale_error {q : ℤ} {x : ℝ} {m : ℕ} (hq : 4≤q)
    (hxl : (q:ℝ)-1/2≤x) (hm : 2≤m)
    (hTl : -(1:ℝ)/2≤T q x m) (hTr : T q x m≤0) :
    TraceError ((2+(m:ℝ)/5)/(2*((q:ℝ)-1/2)^(m-1)))
      (run x (1,1) (U q m m)) (limitP q (T q x m)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have he := actual_error hq hxl hm hTl hTr
  obtain ⟨_,ha,hd,_⟩ := PronicHalfWindow.phase_bounds
    (by linarith : 1≤x) (by omega : 1≤m) hTl hTr
  have hdD := PronicHalfWindow.parameter_bound
    (by linarith : 0<(q:ℝ)-1/2) hxl hd.le ha
  have hc : 0≤2+(m:ℝ)/5 := by positivity
  have hb := mul_le_mul_of_nonneg_left hdD hc
  have hi : (2+(m:ℝ)/5)*(1/(2*((q:ℝ)-1/2)^(m-1)))=
      (2+(m:ℝ)/5)/(2*((q:ℝ)-1/2)^(m-1)) := by ring
  rw [hi] at hb
  exact ⟨he.1.trans hb,he.2.trans hb⟩

end ArithmeticTopology.PronicCoarsePError
#print axioms ArithmeticTopology.PronicCoarsePError.actual_error
#print axioms ArithmeticTopology.PronicCoarsePError.actual_scale_error
