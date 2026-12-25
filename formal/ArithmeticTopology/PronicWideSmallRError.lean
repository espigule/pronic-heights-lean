import ArithmeticTopology.PronicSmallReturnCoefficients
import ArithmeticTopology.PronicWideSmallEstimates
import ArithmeticTopology.PronicReturnAlgebra
import ArithmeticTopology.PronicRError
import ArithmeticTopology.PronicSuffixStability

noncomputable section
namespace ArithmeticTopology.PronicWideSmallRError
open PronicRError
open CentralWords PronicParabolicWords PronicPhaseNormalization
open PronicCentralWords PronicSuffixStability
set_option maxHeartbeats 1500000

private theorem error_identities (q : ℤ) (x : ℝ) (m ell : ℕ)
    (hq : (q:ℝ)-1≠0) (hx : x-1≠0) :
    let δ := (q:ℝ)-x;
    let a := (q:ℝ)-1;
    let r := x-1;
    let A := phase q x m;
    let v := x*(1/2-A);
    let B := (a*(a+1)-1/4)/(a*r);
    let J := 1/a+1/r;
    let I := 1/(a*r);
    let k := x*g x ell-(q:ℝ)*g q ell;
    let L := (ell:ℝ)+1-m+x/r-x/(x+1);
    (RState q x m ell).1-(limitR q ell (T q x m)).1 = δ*(B+1/4)+v^2/r-δ*A*g x ell ∧
    (RState q x m ell).2-(limitR q ell (T q x m)).2 =
      δ*(-B*J+1/2+T q x m-T q x m*I)+k+v^2*(2*r-1)/r^2-2*v*g x ell+
        δ*((m-1)*(x/r)*T q x m+A*g x ell*L) := by
  have hh := PronicReturnAlgebra.coordinate_differences (q:ℝ) x (h q:ℝ)
    (phase q x m) (T q x m) (m:ℝ) (g x ell) (g q ell)
    ((ell:ℝ)+1-m+x/(x-1)-x/(x+1)) hq hx
  dsimp only [RState,limitR,PronicCentralWords.delta]
  simp only [h,Int.cast_mul,Int.cast_sub,Int.cast_one] at hh ⊢
  convert hh using 1 <;> ring

theorem actual_error {q : ℤ} {x : ℝ} {m ell : ℕ} (hq : 4≤q)
    (hxl : (q:ℝ)-1/2≤x) (hm : 4≤m) (hell : ell=0 ∨ ell=1)
    (hTl : -(2:ℝ)/3≤T q x m) (hTr : T q x m≤0) :
    TraceError ((2*(m:ℝ)+8)*((q:ℝ)-x))
      (run x (1,1) (RBase q m ell)) (limitR q ell (T q x m)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have hmR : (4:ℝ)≤m := by exact_mod_cast hm
  have hx1 : 1≤x := by linarith
  have hx : x-1≠0 := by linarith
  have hq1 : (q:ℝ)-1≠0 := by linarith
  obtain ⟨ha0,ha1,hd,he⟩ := PronicReturnWindow.phase_bounds hx1 (by omega : 1≤m) hTl hTr
  obtain ⟨hB0,hB1,hJ0,hJ1,hI0,hI1,hu0,hu1,_⟩ :=
    PronicSmallReturnCoefficients.rational_bounds (a:=(q:ℝ)-1) (r:=x-1) (by linarith) (by linarith)
  obtain ⟨hg0,hg1⟩ := PronicSmallReturnCoefficients.g_bounds (by linarith : 7/2≤x) hell
  obtain ⟨hk0,hk1⟩ := PronicSmallReturnCoefficients.kappa_difference hqR hxl (by linarith) hell
  obtain ⟨hL0,hL1⟩ := PronicSmallReturnCoefficients.L_bounds (by linarith : 7/2≤x) hmR hell
  have ex : x-1+1=x := by ring
  rw [ex] at hu0 hu1
  have hscale := PronicWideSmallEstimates.scalar_errors
    (r:=x-1) (δ:=(q:ℝ)-x) (v:=x*(1/2-phase q x m))
    (A:=phase q x m) (g:=g x ell) (B:=(((q:ℝ)-1)*(((q:ℝ)-1)+1)-1/4)/(((q:ℝ)-1)*(x-1)))
    (J:=1/((q:ℝ)-1)+1/(x-1)) (I:=1/(((q:ℝ)-1)*(x-1)))
    (T:=T q x m) (k:=x*g x ell-(q:ℝ)*g q ell) (m:=(m:ℝ))
    (u:=x/(x-1)) (L:=(ell:ℝ)+1-m+x/(x-1)-x/(x+1))
    (by linarith) hd.le (by linarith)
    (mul_nonneg (by linarith) (by linarith)) he (by linarith) ha1
    hg0 hg1 hB0 hB1 hJ0 hJ1 hI0 hI1 hTl hTr hk0
    (by convert hk1 using 1; ring) hmR hu0 hu1 hL0 hL1
  have hi := error_identities q x m ell hq1 hx
  dsimp only at hi hscale
  rw [R_formula q x hx (by linarith) (by linarith) m ell (by omega) hell]
  constructor
  · rw [hi.2]
    exact hscale.1
  · have hid : (RState q x m ell).1+(RState q x m ell).2-
        ((limitR q ell (T q x m)).1+(limitR q ell (T q x m)).2)=
        ((RState q x m ell).1-(limitR q ell (T q x m)).1)+
        ((RState q x m ell).2-(limitR q ell (T q x m)).2) := by ring
    rw [hid,hi.1,hi.2]
    exact hscale.2

theorem actual_scale_error {q : ℤ} {x : ℝ} {m ell : ℕ} (hq : 4≤q)
    (hxl : (q:ℝ)-1/2≤x) (hm : 4≤m) (hell : ell=0 ∨ ell=1)
    (hTl : -(2:ℝ)/3≤T q x m) (hTr : T q x m≤0) :
    TraceError ((2*(m:ℝ)+8)/(2*((q:ℝ)-1/2)^(m-1)))
      (run x (1,1) (RBase q m ell)) (limitR q ell (T q x m)) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have he := actual_error hq hxl hm hell hTl hTr
  obtain ⟨_,ha,hd,_⟩ := PronicReturnWindow.phase_bounds
    (by linarith : 1≤x) (by omega : 1≤m) hTl hTr
  have hdD := PronicHalfWindow.parameter_bound
    (by linarith : 0<(q:ℝ)-1/2) hxl hd.le ha
  have hb := mul_le_mul_of_nonneg_left hdD (show 0≤2*(m:ℝ)+8 by positivity)
  have hid : (2*(m:ℝ)+8)*(1/(2*((q:ℝ)-1/2)^(m-1)))=(2*(m:ℝ)+8)/(2*((q:ℝ)-1/2)^(m-1)) := by ring
  rw [hid] at hb
  exact ⟨he.1.trans hb,he.2.trans hb⟩

end ArithmeticTopology.PronicWideSmallRError
#print axioms ArithmeticTopology.PronicWideSmallRError.actual_error
#print axioms ArithmeticTopology.PronicWideSmallRError.actual_scale_error
