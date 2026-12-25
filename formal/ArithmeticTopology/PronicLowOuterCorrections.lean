import ArithmeticTopology.PronicLowCorrectionBounds

set_option maxHeartbeats 1600000
noncomputable section
namespace ArithmeticTopology.PronicLowOuterCorrections
open PronicLowCorrectionBounds

/-- Left corrections, including the genuine A_m endpoint word (j=0). -/
theorem left_corrections {q x δ s : ℝ} {m j : ℕ} (hx : 3999/1000≤x)
    (hj : j+4≤m) (hd : 0≤δ) (hs : 0≤s)
    (hphase : s=1-2*δ*x^(m-1)) (hz : x^(j+1)*s≤q) :
    |δ*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-1-((m:ℝ)+j-1)*s)/(x-1))|≤
      1/225+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1)) ∧
    |δ*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-2-((m:ℝ)+j)*s)/(x-1))|≤
      1/225+
      δ*q/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1)) := by
  let k := m-j-1
  let u := δ*x^j/2
  let v := δ*(x^(j+1)*s)/(2*x)
  have hk : 3≤k := by dsimp [k]; omega
  have hkj : j+k=m-1 := by dsimp [k]; omega
  have hkm : (k:ℝ)=(m:ℝ)-j-1 := by
    have he : j+k+1=m := by omega
    have her : (j:ℝ)+(k:ℝ)+1=(m:ℝ) := by exact_mod_cast he
    linarith
  have hjR : (j:ℝ)+4≤(m:ℝ) := by exact_mod_cast hj
  have hx0 : 0<x := by linarith
  have hu0 : 0≤u := by dsimp [u]; positivity
  have hv0 : 0≤v := by dsimp [v]; positivity
  have hq0 : 0≤q := le_trans (by positivity) hz
  have hN0 : 0≤δ*q/(2*x) := by positivity
  have huv : u*s=v := by dsimp [u,v]; rw [pow_succ]; field_simp; ring
  have hu : u≤1/(4*x^k) := by
    have hh : u≤(1/4)/x^k := by
      apply (le_div_iff₀ (pow_pos hx0 k)).mpr
      have he : u*x^k=δ*x^(m-1)/2 := by
        dsimp [u]
        rw [←hkj,pow_add]
        ring
      rw [he]
      linarith
    convert hh using 1
    ring
  have hv : v≤δ*q/(2*x) := by dsimp [v]; gcongr
  have hM : |-((m:ℝ)+j-1)|≤2*(m:ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith [(show 0≤(j:ℝ) from Nat.cast_nonneg j)]
  have hM' : |-((m:ℝ)+j)|≤2*(m:ℝ) := by
    apply abs_le.mpr
    constructor <;> nlinarith [(show 0≤(j:ℝ) from Nat.cast_nonneg j)]
  have hV := (tail_remainder_bounds hx hk hu0 hu hv0 hv (by norm_num : |(1:ℝ)|≤1) hM).1
  have hS := (tail_remainder_bounds hx hk hu0 hu hv0 hv (by norm_num : |(1:ℝ)|≤1) hM').2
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
  exact ⟨hV,hS⟩

/-- Positivity of the right remainder retains a useful cancellation:
the two nonconstant coefficients sum to2m/(x-1). -/
theorem right_corrections {q x δ t : ℝ} {m j : ℕ}
    (hx : 3999/1000≤x) (hm : 11≤m) (hj : j+3≤m) (hd : 0≤δ) (ht : 0≤t)
    (hphase : t=2*δ*x^m-1) (hz : x^(j+1)*t≤2*q) :
    |δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j+((m:ℝ)+j)*t)/(x-1))|≤
      1/225+(δ*q/x)*(2*(m:ℝ))/(x-1) ∧
    |δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j-1+((m:ℝ)+j+1)*t)/(x-1))|≤
      1/225+(δ*q/x)*(2*(m:ℝ))/(x-1) := by
  let k := m-j
  let u := δ*x^j/2
  let v := δ*(x^(j+1)*t)/(2*x)
  have hk : 3≤k := by dsimp [k]; omega
  have hkj : j+k=m := by dsimp [k]; omega
  have hkm : (k:ℝ)=(m:ℝ)-j := by
    have her : (j:ℝ)+(k:ℝ)=(m:ℝ) := by exact_mod_cast hkj
    linarith
  have hkR : (3:ℝ)≤k := by exact_mod_cast hk
  have hmR : (11:ℝ)≤m := by exact_mod_cast hm
  have hj0 : (0:ℝ)≤j := Nat.cast_nonneg j
  have hx0 : 0<x := by linarith
  have hu0 : 0≤u := by dsimp [u]; positivity
  have hv0 : 0≤v := by dsimp [v]; positivity
  have huv : u*t=v := by dsimp [u,v]; rw [pow_succ]; field_simp; ring
  have hue : u=(1+t)/(4*x^k) := by
    apply (eq_div_iff (by positivity : 4*x^k≠0)).mpr
    have he : u*(4*x^k)=2*δ*x^m := by
      dsimp [u]
      rw [←hkj,pow_add]
      ring
    rw [he,hphase]
    ring
  have hu : u≤1/(4*x^k)+v := by
    have hbase : 1/(4*x^k)≤u := by rw [hue]; gcongr; linarith
    have htbase := mul_le_mul_of_nonneg_right hbase ht
    rw [huv] at htbase
    calc
      u=1/(4*x^k)+t/(4*x^k) := by rw [hue]; ring
      _ ≤ 1/(4*x^k)+v := by
        apply add_le_add_left _ _
        convert htbase using 1
        ring
  have hv : v≤δ*q/x := by
    calc
      v≤δ*(2*q)/(2*x) := by dsimp [v]; gcongr
      _ = _ := by ring
  have hV := positive_remainder_bound hx hk hu0 hu hv0 hv
    (show 0≤(k:ℝ) by positivity) (le_refl (k:ℝ))
    (show 1≤(m:ℝ)+j by linarith) (show (k:ℝ)+((m:ℝ)+j)=2*m by linarith)
  have hS := positive_remainder_bound hx hk hu0 hu hv0 hv
    (show 0≤(k:ℝ)-1 by linarith) (show (k:ℝ)-1≤(k:ℝ) by linarith)
    (show 1≤(m:ℝ)+j+1 by linarith) (show ((k:ℝ)-1)+((m:ℝ)+j+1)=2*m by linarith)
  have eV : u*(1/(x-1)^2+(k:ℝ)/(x-1))+v*(-1/(x-1)^2+((m:ℝ)+j)/(x-1))=
      δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j+((m:ℝ)+j)*t)/(x-1)) := by
    rw [←huv,hkm]
    dsimp [u]
    ring
  have eS : u*(1/(x-1)^2+((k:ℝ)-1)/(x-1))+v*(-1/(x-1)^2+((m:ℝ)+j+1)/(x-1))=
      δ*x^j/2*((1-t)/(x-1)^2+((m:ℝ)-j-1+((m:ℝ)+j+1)*t)/(x-1)) := by
    rw [←huv,hkm]
    dsimp [u]
    ring
  rw [eV] at hV
  rw [eS] at hS
  exact ⟨hV,hS⟩

end ArithmeticTopology.PronicLowOuterCorrections
#print axioms ArithmeticTopology.PronicLowOuterCorrections.left_corrections
#print axioms ArithmeticTopology.PronicLowOuterCorrections.right_corrections
