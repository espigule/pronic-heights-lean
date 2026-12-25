import ArithmeticTopology.PronicRError

noncomputable section
namespace ArithmeticTopology.PronicRLimitBound
open PronicRError PronicCentralWords PronicSuffixStability

private theorem kappa_bound {q : ℝ} (hq : 4≤q) {ell : ℕ} (hell : ell=0 ∨ ell=1) :
    0≤q*g q ell ∧ q*g q ell≤5/3 := by
  have hq0 : 0<q := by linarith
  have ha : 0<q-1 := by linarith
  have hb : (q+1)/(q-1)≤5/3 :=
    (div_le_div_iff₀ ha (by norm_num)).mpr (by linarith)
  constructor
  · dsimp [g]; positivity
  · rcases hell with rfl | rfl
    · have he : q*g q 0=(q+1)/(q-1) := by dsimp [g]; field_simp; ring
      rw [he]
      exact hb
    · have he : q*g q 1=((q+1)/(q-1))/q := by dsimp [g]; field_simp; ring
      rw [he]
      exact (div_le_self (by positivity : 0≤(q+1)/(q-1)) (by linarith : 1≤q)).trans hb

private theorem scalar_bound {a T κ k : ℝ} (ha : 3≤a)
    (hT0 : -(2:ℝ)/3≤T) (hT1 : T≤0) (hk0 : 0≤κ) (hk1 : κ≤5/3)
    (hshift0 : 0≤k) (hshift1 : k≤(a+1)/4) :
    let P := a+1-(a+1)^2/(4*a);
    let V := -a/2-7/4-1/a+1/(4*a^2)-(a+2+1/a)*T+κ;
    |V+k|≤2*(a+1) ∧ |P+V+2*k|≤2*(a+1) := by
  have ha0 : 0<a := by linarith
  have hi0 : 0≤1/a := by positivity
  have hi1 : 1/a≤1/3 := (div_le_div_iff₀ ha0 (by norm_num)).mpr (by linarith)
  have hj0 : 0≤1/(4*a^2) := by positivity
  have hj1 : 1/(4*a^2)≤1/36 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [ha]
  have ht0 : 0≤-(a+2+1/a)*T := mul_nonneg_of_nonpos_of_nonpos (by linarith) hT1
  have ht1 : -(a+2+1/a)*T≤(a+2+1/a)*(2/3) := by
    have hp := mul_le_mul_of_nonneg_left hT0 (by linarith : 0≤a+2+1/a)
    nlinarith only [hp]
  have hP0 : 0≤a+1-(a+1)^2/(4*a) := by
    have hP := (div_le_iff₀ (by positivity : 0<4*a)).mpr
      (show (a+1)^2≤(a+1)*(4*a) by nlinarith only [ha])
    linarith
  have hP1 : a+1-(a+1)^2/(4*a)≤a+1 := by
    have hh : 0≤(a+1)^2/(4*a) := by positivity
    linarith
  dsimp only
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [ha,hi0,hi1,hj0,hj1,ht0,ht1,hk0,hk1,hP0,hP1,hshift0,hshift1]

theorem shifted_limit_trace_bound {q : ℤ} {T k : ℝ} {ell : ℕ} (hq : 4≤q)
    (hell : ell=0 ∨ ell=1) (hl : -(2:ℝ)/3≤T) (hr : T≤0)
    (hkz : 0≤k) (hkq : k≤(q:ℝ)/4) :
    TraceBound (2*(q:ℝ)) ((limitR q ell T).1+k,(limitR q ell T).2+k) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have ha : (q:ℝ)-1≠0 := by linarith
  obtain ⟨hk0,hk1⟩ := kappa_bound hqR hell
  have hp : (limitR q ell T).1=((q:ℝ)-1)+1-(((q:ℝ)-1)+1)^2/(4*((q:ℝ)-1)) := by
    dsimp [limitR,PronicParabolicWords.h]
    push_cast
    field_simp [ha]
    ring
  have hv : (limitR q ell T).2 = -((q:ℝ)-1)/2-7/4-1/((q:ℝ)-1)+1/(4*((q:ℝ)-1)^2)
      -(((q:ℝ)-1)+2+1/((q:ℝ)-1))*T+(q:ℝ)*g q ell := by
    dsimp [limitR,PronicParabolicWords.h]
    push_cast
    field_simp [ha]
    ring
  have hb := scalar_bound (a:=(q:ℝ)-1) (T:=T) (κ:=(q:ℝ)*g q ell) (by linarith) hl hr hk0 hk1 hkz (by simpa using hkq)
  change |(limitR q ell T).2+k|≤2*(q:ℝ) ∧ |((limitR q ell T).1+k)+((limitR q ell T).2+k)|≤2*(q:ℝ)
  rw [hp,hv]
  convert hb using 1 <;> ring

end ArithmeticTopology.PronicRLimitBound
#print axioms ArithmeticTopology.PronicRLimitBound.shifted_limit_trace_bound
