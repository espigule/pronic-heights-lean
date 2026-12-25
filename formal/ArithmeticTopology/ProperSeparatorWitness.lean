import ArithmeticTopology.UpperVerticalSeparator
import ArithmeticTopology.ProperUniformModel

/-! An explicit nonreal witness on the right side of the proper separator. -/
noncomputable section
open Set
namespace ArithmeticTopology.ProperSeparatorWitness

/-- The small positive correction is obtained by the intermediate value theorem. -/
theorem exists_correction {p : ℝ} (hp : 0<p) :
    ∃ a : ℝ, 0<a ∧ a≤1/p^2 ∧ a*(p+a)^2=1 := by
  have hp2 : 0<p^2 := sq_pos_of_pos hp
  have hb : 0≤1/p^2 := by positivity
  have he : 1≤(1/p^2)*(p+1/p^2)^2 := by
    have hh : p^2≤(p+1/p^2)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hh hb
    have hid : (1/p^2)*p^2=1 := by field_simp
    linarith
  obtain ⟨a,ha,heq⟩ := intermediate_value_Icc hb
    (show ContinuousOn (fun a : ℝ => a*(p+a)^2) (Icc 0 (1/p^2)) by fun_prop)
    (show (1:ℝ) ∈ Icc (0*(p+0)^2) ((1/p^2)*(p+1/p^2)^2) from ⟨by norm_num,he⟩)
  refine ⟨a,?_,ha.2,heq⟩
  by_contra hn
  have : a=0 := by linarith [ha.1]
  simp [this] at heq

def witness (p a : ℝ) : ℂ := ⟨p+a/2,Real.sqrt (p*a+3*a^2/4)⟩

theorem witness_im_pos {p a : ℝ} (hp : 0<p) (ha : 0<a) :
    0<(witness p a).im := by
  change 0<Real.sqrt _
  apply Real.sqrt_pos.2
  nlinarith [mul_pos hp ha]

theorem witness_im_sq {p a : ℝ} (hp : 0<p) (ha : 0<a) :
    (witness p a).im^2=p*a+3*a^2/4 := by
  exact Real.sq_sqrt (by nlinarith [mul_pos hp ha])

theorem witness_cubic {p a : ℝ} (hp : 0<p) (ha : 0<a)
    (he : a*(p+a)^2=1) :
    (witness p a)^3-2*(p:ℂ)*(witness p a)^2+(p:ℂ)^2*witness p a+1=0 := by
  have hs := witness_im_sq hp ha
  change (Real.sqrt (p*a+3*a^2/4))^2=p*a+3*a^2/4 at hs
  norm_num [pow_succ] at hs
  apply Complex.ext
  · norm_num [witness,pow_succ,Complex.mul_re,Complex.mul_im]
    linear_combination -he-(p+3*a/2)*hs
  · norm_num [witness,pow_succ,Complex.mul_re,Complex.mul_im]
    linear_combination -(Real.sqrt (p*a+3*(a*a)/4))*hs

/-- The cubic witness has the bounded address
2p−1,−(p−1)²,−((p−1)²+1),−((p−1)²+1),... . -/
theorem witness_mem_core {p : ℤ} (hp : 5≤p) {a : ℝ} (ha : 0<a)
    (he : a*((p:ℝ)+a)^2=1) :
    witness p a ∈ coreClosure (p^2-2*p+2) := by
  have hpr : (5:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hn : 1<‖witness p a‖ := by
    have := Complex.re_le_norm (witness p a)
    change (p:ℝ)+a/2≤‖witness p a‖ at this
    linarith
  have hH0 : 0≤p^2-2*p+2 := by nlinarith [sq_nonneg (p-1)]
  let h : ℕ := (p^2-2*p+2).toNat
  have hhcast : (h:ℤ)=p^2-2*p+2 := Int.toNat_of_nonneg hH0
  have hh : 1≤h := by
    have : (1:ℤ)≤h := by rw [hhcast]; nlinarith [sq_nonneg (p-1)]
    exact_mod_cast this
  rw [← hhcast]
  apply GeometricInputs.nonreal_rootClosure_mem_core _ (ne_of_gt (witness_im_pos hp0 ha))
  apply (Annulus.exterior_rootClosure_iff_hasSum_digits hh hn).mpr
  let B : ℤ := (p-1)^2
  let d : ℕ→ℤ := fun n => if n=0 then 2*p-1 else if n=1 then -B else -(B+1)
  have hB : 0≤B := by dsimp [B]; positivity
  have hBh : B+1=(h:ℤ) := by rw [hhcast]; dsimp [B]; ring
  refine ⟨d,?_,?_⟩
  · intro n
    dsimp [d]
    split_ifs
    · rw [abs_of_nonneg (by omega : 0≤2*p-1),hhcast]
      nlinarith
    · rw [abs_neg,abs_of_nonneg hB]
      omega
    · rw [abs_neg,abs_of_nonneg (by omega : 0≤B+1)]
      exact le_of_eq hBh
  · let c := witness (p:ℝ) a
    have hc : c≠0 := ne_zero_of_norm_ne_zero (by dsimp [c]; linarith)
    have hc1 : c≠1 := by
      intro heq
      have : ‖c‖=1 := by rw [heq,norm_one]
      dsimp [c] at this
      linarith
    have hz : ‖c⁻¹‖<1 := by
      rw [norm_inv]
      exact (inv_lt_one₀ (by dsimp [c]; linarith)).mpr hn
    have hz1 : (1:ℂ)-c⁻¹≠0 := by
      intro heq
      exact hc1 (inv_eq_one.mp (by linear_combination -heq))
    have hpoly : c^3-2*(p:ℂ)*c^2+(p:ℂ)^2*c+1=0 := witness_cubic hp0 ha he
    have heq : (-(B+1:ℤ):ℂ)*(c⁻¹)^3*(1-c⁻¹)⁻¹ =
        1-(2*(p:ℂ)-1)*c⁻¹+(B:ℂ)*(c⁻¹)^2 := by
      rw [← div_eq_mul_inv]
      apply (div_eq_iff hz1).mpr
      field_simp [hc]
      dsimp [B]
      push_cast
      linear_combination -c^4*hpoly
    apply (hasSum_nat_add_iff' 2).mp
    have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left (((-(B+1:ℤ):ℂ))*(c⁻¹)^3)
    rw [heq] at hg
    convert hg using 1
    · ext n
      have hn0 : n+2≠0 := by omega
      have hn1 : n+2≠1 := by omega
      simp only [d,hn0,hn1,↓reduceIte]
      push_cast
      dsimp [c]
      ring
    · simp [d,Finset.sum_range_succ]
      dsimp [c]
      ring

/-- This witness is strictly to the right of every upper graph with k≤1. -/
theorem witness_right {p a k : ℝ} (hp : 5≤p) (ha : 0<a) (hab : a≤1/p^2)
    (hk : k≤1) :
    p-1/(2*p)+(witness p a).im^2/p+k/p^3 < (witness p a).re := by
  have hp0 : 0<p := by linarith
  have hp2 : 0<p^2 := sq_pos_of_pos hp0
  have hap : a*p^2≤1 := (le_div_iff₀ hp2).mp hab
  have ha25 : a≤1/25 := by nlinarith [mul_nonneg (le_of_lt ha) (show 0≤p^2-25 by nlinarith)]
  have hpa : p*a≤1/5 := by nlinarith [mul_nonneg (le_of_lt ha) (show 0≤p*(p-5) by nlinarith)]
  have hT : (witness p a).im^2<1/4 := by
    rw [witness_im_sq hp0 ha]
    nlinarith [sq_nonneg (a-1/25)]
  have hm := mul_lt_mul_of_pos_right hT hp2
  have hnum : 2*(witness p a).im^2*p^2+2*k < p^2 := by nlinarith
  have hgraph : p-1/(2*p)+(witness p a).im^2/p+k/p^3<p := by
    apply (sub_lt_zero).mp
    have hid : p-1/(2*p)+(witness p a).im^2/p+k/p^3-p =
        (2*(witness p a).im^2*p^2+2*k-p^2)/(2*p^3) := by
      field_simp
      ring
    rw [hid]
    exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  change _<p+a/2
  linarith

/-- An actual nonreal point strictly right of the proper separator's upper graph. -/
theorem exists_right_witness {p h : ℤ} (hp : 5≤p) (hh : p^2-2*p+2≤h)
    {k : ℝ} (hk : k≤1) : ∃ c : ℂ, c∈coreClosure h ∧
      (p:ℝ)-1/(2*(p:ℝ))+c.im^2/(p:ℝ)+k/(p:ℝ)^3<c.re := by
  have hpr : (5:ℝ)≤p := by exact_mod_cast hp
  obtain ⟨a,ha,hab,he⟩ := exists_correction (show (0:ℝ)<p by linarith)
  exact ⟨witness p a,coreClosure_mono hh (witness_mem_core hp ha he),
    witness_right hpr ha hab hk⟩

end ArithmeticTopology.ProperSeparatorWitness
