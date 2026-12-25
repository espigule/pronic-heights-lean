import ArithmeticTopology.ProperSeparatorWitness
import ArithmeticTopology.CoreRadialBound

noncomputable section
open Set
namespace ArithmeticTopology.HeightTenWitness
open ProperSeparatorWitness

theorem witness_mem_core_from_four {p : ℤ} (hp : 4≤p) {a : ℝ} (ha : 0<a)
    (he : a*((p:ℝ)+a)^2=1) :
    witness p a ∈ coreClosure (p^2-2*p+2) := by
  have hpr : (4:ℝ)≤p := by exact_mod_cast hp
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


/-- The proper curve at p=4 has an explicit nonreal witness already at height10. -/
theorem exists_outer_witness : ∃c:ℂ,c∈coreClosure 10 ∧ (1243/320:ℝ)+c.im^2/4<c.re := by
  obtain ⟨a,ha,hab,he⟩ := exists_correction (by norm_num : (0:ℝ)<4)
  have hmem := witness_mem_core_from_four (p:=4) (by norm_num) ha (by norm_num at he ⊢; exact he)
  norm_num at hmem
  refine ⟨witness 4 a,hmem,?_⟩
  have hs := witness_im_sq (by norm_num : (0:ℝ)<4) ha
  norm_num at hab hs
  have hT : (witness 4 a).im^2<1/3 := by
    nlinarith [sq_nonneg (a-1/16)]
  change 1243/320+(witness 4 a).im^2/4<4+a/2
  linarith

def lowerGraph (T:ℝ) : ℝ := 24809/6400+(3/8)*T
def upperGraph (T:ℝ) : ℝ := 1243/320+T/4

theorem upper_tail_excluded {c:ℂ} (hT:2≤c.im^2) (hx:c.re=upperGraph (c.im^2)) :
    c∉coreClosure 11 := by
  intro hc
  have hnorm := CoreRadialBound.core_norm_bound (h:=11) (by norm_num) hc
  have hre := Complex.re_le_norm c
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤11)
  have hs0 := Real.sqrt_nonneg (11:ℝ)
  dsimp [upperGraph] at hx
  norm_num at hnorm
  nlinarith

end ArithmeticTopology.HeightTenWitness
