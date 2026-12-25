import ArithmeticTopology.PronicPError

noncomputable section
namespace ArithmeticTopology.PronicSmallPLimitBound
open PronicPError PronicSuffixStability

private theorem scalar_bound {a T : ℝ} (ha : 3≤a)
    (hl : -(1:ℝ)/2≤T) (hr : T≤0) :
    let P := -a+3/4-1/(4*a);
    let V := 3/4-1/a+1/(4*a^2)-(1+1/a)*T;
    |V|≤a+1 ∧ |P+V|≤a+1 := by
  have ha0 : 0<a := by linarith
  have hi0 : 0≤1/a := by positivity
  have hi1 : 1/a≤1/3 := (div_le_div_iff₀ ha0 (by norm_num)).mpr (by linarith)
  have hj0 : 0≤1/(4*a^2) := by positivity
  have hj1 : 1/(4*a^2)≤1/36 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith only [ha]
  have hk : 1/(4*a)=1/a/4 := by ring
  have ht0 : 0≤-(1+1/a)*T := mul_nonneg_of_nonpos_of_nonpos (by linarith) hr
  have ht1 : -(1+1/a)*T≤2/3 := by
    have hp := mul_le_mul_of_nonneg_left hl (by linarith : 0≤1+1/a)
    nlinarith only [hp,hi1]
  dsimp only
  rw [hk]
  constructor <;> apply abs_le.mpr <;> constructor <;>
    nlinarith only [ha,hi0,hi1,hj0,hj1,ht0,ht1]

theorem limit_trace_bound {q : ℤ} {T : ℝ} (hq : 4≤q)
    (hl : -(1:ℝ)/2≤T) (hr : T≤0) : TraceBound (q:ℝ) (limitP q T) := by
  have hqR : (4:ℝ)≤q := by exact_mod_cast hq
  have ha : (q:ℝ)-1≠0 := by linarith
  have hp : (limitP q T).1 = -((q:ℝ)-1)+3/4-1/(4*((q:ℝ)-1)) := by
    dsimp [limitP,PronicParabolicWords.b]
    push_cast
    field_simp [ha]
    ring
  have hv : (limitP q T).2 = 3/4-1/((q:ℝ)-1)+1/(4*((q:ℝ)-1)^2)
      -(1+1/((q:ℝ)-1))*T := by
    dsimp [limitP,PronicParabolicWords.b]
    push_cast
    field_simp [ha]
    ring
  have hb := scalar_bound (a:=(q:ℝ)-1) (T:=T) (by linarith) hl hr
  change |(limitP q T).2|≤(q:ℝ) ∧ |(limitP q T).1+(limitP q T).2|≤(q:ℝ)
  rw [hp,hv]
  convert hb using 1 <;> ring

end ArithmeticTopology.PronicSmallPLimitBound
#print axioms ArithmeticTopology.PronicSmallPLimitBound.limit_trace_bound
