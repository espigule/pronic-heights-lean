import ArithmeticTopology.PronicCorrectionBounds
import ArithmeticTopology.PronicEnvelopeBounds

/-! The physical phase relations imply the actual variable-layer correction bounds. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicOuterCorrections
open PronicCorrectionBounds PronicEnvelopeBounds

/-- Left corrections, including the genuine A_m endpoint word (j=0). -/
theorem left_corrections {q x δ s : ℝ} {m j : ℕ} (hx : 2≤x)
    (hj : j+2≤m) (hd : 0≤δ) (hs : 0≤s)
    (hphase : s=1-2*δ*x^(m-1)) (hz : x^(j+1)*s≤q) :
    |δ*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-1-((m:ℝ)+j-1)*s)/(x-1))|≤
      1/(4*x)*(1/(x-1)^2+1/(x-1))+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1)) ∧
    |δ*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-2-((m:ℝ)+j)*s)/(x-1))|≤
      (1/4)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1)) := by
  let k := m-j-1
  let u := δ*x^j/2
  let v := δ*(x^(j+1)*s)/(2*x)
  have hk : 1≤k := by dsimp [k]; omega
  have hkj : j+k=m-1 := by dsimp [k]; omega
  have hkm : (k:ℝ)=(m:ℝ)-j-1 := by
    have he : j+k+1=m := by omega
    have her : (j:ℝ)+(k:ℝ)+1=(m:ℝ) := by exact_mod_cast he
    linarith
  have hjR : (j:ℝ)+2≤(m:ℝ) := by exact_mod_cast hj
  have hx0 : 0<x := by linarith
  have hu0 : 0≤u := by dsimp [u]; positivity
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hq0 : 0≤q := le_trans (by positivity) hz
  have hN0 : 0≤δ*q/(2*x) := by positivity
  have huv : u*s=v := by dsimp [u,v]; rw [pow_succ]; field_simp; ring
  have hu : u≤(1/4)/x^k := by
    apply (le_div_iff₀ (pow_pos hx0 k)).mpr
    have he : u*x^k=δ*x^(m-1)/2 := by
      dsimp [u]
      rw [←hkj,pow_add]
      ring
    rw [he]
    linarith
  have hv : v≤δ*q/(2*x) := by dsimp [v]; gcongr
  have hM : |-((m:ℝ)+j-1)|≤2*(m:ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith [(show 0≤(j:ℝ) from Nat.cast_nonneg j)]
  have hM' : |-((m:ℝ)+j)|≤2*(m:ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith [(show 0≤(j:ℝ) from Nat.cast_nonneg j)]
  have hV := (scaled_remainder_bounds hx hk hu0 hu hv0 hv
    (by norm_num : (0:ℝ)≤1/4) hN0 (by norm_num : |(1:ℝ)|≤1) hM).1
  have hS := (scaled_remainder_bounds hx hk hu0 hu hv0 hv
    (by norm_num : (0:ℝ)≤1/4) hN0 (by norm_num : |(1:ℝ)|≤1) hM').2
  have eV : u*(1/(x-1)^2+(k:ℝ)/(x-1))+v*(1/(x-1)^2+-((m:ℝ)+j-1)/(x-1))=
      δ*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-1-((m:ℝ)+j-1)*s)/(x-1)) := by
    rw [←huv,hkm]
    dsimp [u]
    ring
  have eS : u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))+v*(1/(x-1)^2+-((m:ℝ)+j)/(x-1))=
      δ*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-2-((m:ℝ)+j)*s)/(x-1)) := by
    rw [←huv,hkm]
    dsimp [u]
    ring
  rw [eV] at hV
  rw [eS] at hS
  refine ⟨?_,hS⟩
  convert hV using 1; ring

/-- Right corrections use the actual phase equation and the actual layer
bound z<=2q, so the 4/5 factor is proved rather than assumed. -/
theorem right_corrections {q x δ t : ℝ} {m j : ℕ} (hq : 8≤q)
    (hx : q-1/2≤x) (hj : j+1≤m) (hd : 0≤δ) (ht : 0≤t)
    (hphase : t=2*δ*x^m-1) (hz : x^(j+1)*t≤2*q) :
    |δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j+((m:ℝ)+j)*t)/(x-1))|≤
      (4/5)/x*(1/(x-1)^2+1/(x-1))+
      δ*q/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1)) ∧
    |δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j-1+((m:ℝ)+j+1)*t)/(x-1))|≤
      (4/5)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
      δ*q/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1)) := by
  let k := m-j
  let u := δ*x^j/2
  let v := δ*(x^(j+1)*t)/(2*x)
  have hk : 1≤k := by dsimp [k]; omega
  have hkj : j+k=m := by dsimp [k]; omega
  have hkm : (k:ℝ)=(m:ℝ)-j := by
    have her : (j:ℝ)+(k:ℝ)=(m:ℝ) := by exact_mod_cast hkj
    linarith
  have hjR : (j:ℝ)+1≤(m:ℝ) := by exact_mod_cast hj
  have hx2 : 2≤x := by linarith
  have hx0 : 0<x := by linarith
  have hu0 : 0≤u := by dsimp [u]; positivity
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hq0 : 0≤q := by linarith
  have hN0 : 0≤δ*q/x := by positivity
  have huv : u*t=v := by dsimp [u,v]; rw [pow_succ]; field_simp; ring
  have hpow : 1≤x^j := one_le_pow₀ (by linarith : 1≤x)
  have hxt : x*t≤2*q := by
    have he : x*t≤x^(j+1)*t := by
      rw [pow_succ]
      nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (mul_nonneg hx0.le ht)]
    exact le_trans he hz
  have htq : t≤2*q/x := (le_div_iff₀ hx0).mpr (by nlinarith)
  have hqx : q/x≤16/15 := (ratio_bounds hq hx).2.2.2.2.2.2.2.1
  have htb : t≤32/15 := by nlinarith
  have hu : u≤(4/5)/x^k := by
    apply (le_div_iff₀ (pow_pos hx0 k)).mpr
    have he : u*x^k=δ*x^m/2 := by
      dsimp [u]
      rw [←hkj,pow_add]
      ring
    rw [he]
    linarith
  have hv : v≤δ*q/x := by
    calc
      v≤δ*(2*q)/(2*x) := by dsimp [v]; gcongr
      _ = _ := by ring
  have hM : |(m:ℝ)+j|≤2*((m:ℝ)+1) := by
    apply abs_le.mpr
    constructor <;> nlinarith [(show 0≤(j:ℝ) from Nat.cast_nonneg j)]
  have hM' : |(m:ℝ)+j+1|≤2*((m:ℝ)+1) := by
    apply abs_le.mpr
    constructor <;> nlinarith [(show 0≤(j:ℝ) from Nat.cast_nonneg j)]
  have hV := (scaled_remainder_bounds hx2 hk hu0 hu hv0 hv
    (by norm_num : (0:ℝ)≤4/5) hN0 (by norm_num : |(-1:ℝ)|≤1) hM).1
  have hS := (scaled_remainder_bounds hx2 hk hu0 hu hv0 hv
    (by norm_num : (0:ℝ)≤4/5) hN0 (by norm_num : |(-1:ℝ)|≤1) hM').2
  have eV : u*(1/(x-1)^2+(k:ℝ)/(x-1))+v*((-1)/(x-1)^2+((m:ℝ)+j)/(x-1))=
      δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j+((m:ℝ)+j)*t)/(x-1)) := by
    rw [←huv,hkm]
    dsimp [u]
    ring
  have eS : u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))+v*((-1)/(x-1)^2+((m:ℝ)+j+1)/(x-1))=
      δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j-1+((m:ℝ)+j+1)*t)/(x-1)) := by
    rw [←huv,hkm]
    dsimp [u]
    ring
  rw [eV] at hV
  rw [eS] at hS
  exact ⟨hV,hS⟩

end ArithmeticTopology.PronicOuterCorrections
#print axioms ArithmeticTopology.PronicOuterCorrections.left_corrections
#print axioms ArithmeticTopology.PronicOuterCorrections.right_corrections
