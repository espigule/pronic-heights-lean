import ArithmeticTopology.HeightTwentyOneSeparator

/-! Uniform actual-core vertical separation in the lower pronic block. -/

noncomputable section
open Set
namespace ArithmeticTopology.UniformVerticalSeparator
open FinitePrefixExclusion SupportCoordinateBounds CorePrefixExclusion

def cut (a : ℝ) : ℝ := a+(a-1)/(a^2+1)

theorem cut_gt_one {a : ℝ} (ha : 3 ≤ a) : 1 < cut a := by
  have hd : 0 < a^2+1 := by positivity
  have hp : 0 ≤ (a-1)/(a^2+1) := div_nonneg (by linarith) (le_of_lt hd)
  dsimp [cut]
  linarith

theorem cut_lt_add_half {a : ℝ} (ha : 3 ≤ a) : cut a < a+1/2 := by
  have hd : 0 < a^2+1 := by positivity
  have hf : (a-1)/(a^2+1) < 1/2 := (div_lt_iff₀ hd).mpr (by nlinarith [sq_nonneg (a-1)])
  dsimp [cut]
  linarith

/-- Both denominator-cleared margins have positive shifted coefficients. -/
theorem cut_margins {a Q : ℝ} (ha : 3 ≤ a) (hQ : Q ≤ a^2-3) :
    0 < (2*cut a-(2*a-1))*(cut a-1)^2-Q ∧
    0 < (2*cut a*(2*a)-3*(cut a)^2)*(cut a-1)^2-Q*((cut a-1)^2+1) := by
  have hd : 0 < a^2+1 := by positivity
  have hd0 : a^2+1 ≠ 0 := ne_of_gt hd
  have ht : 0 ≤ a-3 := by linarith
  have heA : ((2*cut a-(2*a-1))*(cut a-1)^2-(a^2-3))*(a^2+1)^3 =
      4*(a-3)^5+53*(a-3)^4+292*(a-3)^3+834*(a-3)^2+1240*(a-3)+776 := by
    dsimp [cut]
    field_simp
    ring
  have heB : ((2*cut a*(2*a)-3*(cut a)^2)*(cut a-1)^2-(a^2-3)*((cut a-1)^2+1))*(a^2+1)^4 =
      (a-3)^8+32*(a-3)^7+407*(a-3)^6+2830*(a-3)^5+12021*(a-3)^4+
        32284*(a-3)^3+53852*(a-3)^2+51200*(a-3)+21312 := by
    dsimp [cut]
    field_simp
    ring
  have hA : 0 < (2*cut a-(2*a-1))*(cut a-1)^2-(a^2-3) := by
    apply pos_of_mul_pos_left (b := (a^2+1)^3) _ (by positivity)
    rw [heA]
    positivity
  have hB : 0 < (2*cut a*(2*a)-3*(cut a)^2)*(cut a-1)^2-(a^2-3)*((cut a-1)^2+1) := by
    apply pos_of_mul_pos_left (b := (a^2+1)^4) _ (by positivity)
    rw [heB]
    positivity
  constructor
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hQ) (show 0 ≤ (cut a-1)^2+1 by positivity)]

/-- Two strict first-digit margins exclude the complete vertical line. -/
theorem vertical_escape_of_margins {h : ℕ} {x : ℝ} {k : ℤ} (hx : 1 < x)
    (hA : 0 < (2*x-(k:ℝ))*(x-1)^2-h)
    (hB : 0 < (2*x*((k:ℝ)+1)-3*x^2)*(x-1)^2-h*((x-1)^2+1))
    {c : ℂ} (hc : c.re=x) : CorePrefixExclusion.Escapes h c 1 (2*c.re,1) := by
  right
  intro d
  change Exit h c (step c d.val (2*c.re,1))
  by_cases hd : d.val ≤ k
  · left
    have hdr : (d.val:ℝ) ≤ k := by exact_mod_cast hd
    have ha := le_abs_self (2*x-(d.val:ℝ))
    have hm := mul_le_mul_of_nonneg_right ha (sq_nonneg (x-1))
    have hdk := mul_nonneg (sub_nonneg.mpr hdr) (sq_nonneg (x-1))
    dsimp [step]
    rw [hc]
    nlinarith
  · right
    have hdr : (k:ℝ)+1 ≤ (d.val:ℝ) := by exact_mod_cast (show k+1 ≤ d.val by omega)
    have ha := neg_le_abs (2*x*(2*x-(d.val:ℝ))-(x^2+c.im^2))
    have hm := mul_le_mul_of_nonneg_right ha (sq_nonneg (x-1))
    have hdg := mul_nonneg (mul_nonneg (show 0 ≤ 2*x by linarith) (sub_nonneg.mpr hdr)) (sq_nonneg (x-1))
    have hy := mul_nonneg (sq_nonneg c.im) (sq_nonneg (x-1))
    dsimp [step]
    simp only [mul_one]
    rw [hc]
    nlinarith

theorem cut_not_mem_core {h : ℕ} (hh : 1 ≤ h) {q : ℤ} (hq : 3 ≤ q)
    (hupper : (h:ℝ) ≤ (q:ℝ)^2-3) {c : ℂ} (hc : c.re=cut q) :
    c ∉ coreClosure (h:ℤ) := by
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨hA,hB⟩ := cut_margins hqr hupper
  have hk : ((2*q-1:ℤ):ℝ) = 2*(q:ℝ)-1 := by push_cast; ring
  apply escapes_not_mem_core hh (hc ▸ cut_gt_one hqr)
  apply vertical_escape_of_margins (k := 2*q-1) (cut_gt_one hqr) _ _ hc
  · simpa [hk] using hA
  · convert hB using 1
    rw [hk]
    ring

def eta (q : ℤ) : ℂ := ⟨(q:ℝ)+1/2,Real.sqrt 3/2⟩

theorem eta_im_ne_zero (q : ℤ) : (eta q).im ≠ 0 := by
  dsimp [eta]
  positivity

theorem eta_norm_gt_one {q : ℤ} (hq : 3 ≤ q) : 1 < ‖eta q‖ := by
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hr := Complex.re_le_norm (eta q)
  change (q:ℝ)+1/2 ≤ ‖eta q‖ at hr
  linarith

theorem eta_quadratic (q : ℤ) :
    (eta q)^2-(2*(q:ℂ)+1)*(eta q)+((q:ℂ)^2+q+1)=0 := by
  apply Complex.ext <;> norm_num [eta,pow_two,Complex.mul_re,Complex.mul_im]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · ring

/-- Every height in the lower pronic block contains a genuine outer witness. -/
theorem eta_mem_core {h : ℕ} {q : ℤ} (hq : 3 ≤ q)
    (hl : q*(q-1)+1 ≤ (h:ℤ)) : eta q ∈ coreClosure (h:ℤ) := by
  have hh : 1 ≤ h := by
    have : (1:ℤ) ≤ h := by nlinarith
    exact_mod_cast this
  apply GeometricInputs.nonreal_rootClosure_mem_core _ (eta_im_ne_zero q)
  apply (Annulus.exterior_rootClosure_iff_hasSum_digits hh (eta_norm_gt_one hq)).mpr
  let Q : ℤ := q*q-q+1
  have hQ0 : 0 ≤ Q := by dsimp [Q]; nlinarith
  have hQh : Q ≤ (h:ℤ) := by dsimp [Q]; nlinarith
  have hhead : |2*q| ≤ (h:ℤ) := by rw [abs_of_nonneg (by omega : 0 ≤ 2*q)]; nlinarith
  let d : ℕ → ℤ := fun n => if n=0 then 2*q else -Q
  refine ⟨d,?_,?_⟩
  · intro n
    dsimp [d]
    split_ifs
    · exact hhead
    · simpa only [abs_neg,abs_of_nonneg hQ0] using hQh
  · have hc : eta q ≠ 0 := ne_zero_of_norm_ne_zero (by linarith [eta_norm_gt_one hq])
    have hc1 : eta q ≠ 1 := by
      intro he
      have hn := eta_norm_gt_one hq
      simp only [he,norm_one,lt_self_iff_false] at hn
    have hz : ‖(eta q)⁻¹‖ < 1 := by
      rw [norm_inv]
      exact (inv_lt_one₀ (by linarith [eta_norm_gt_one hq])).mpr (eta_norm_gt_one hq)
    have heq : (-(Q:ℂ)) * ((eta q)⁻¹)^2 * (1-(eta q)⁻¹)⁻¹ =
        1-(2*(q:ℂ))*(eta q)⁻¹ := by
      have hz1 : (1:ℂ)-(eta q)⁻¹ ≠ 0 := by
        intro he
        have hi : (eta q)⁻¹=1 := by linear_combination -he
        exact hc1 (inv_eq_one.mp hi)
      rw [← div_eq_mul_inv]
      apply (div_eq_iff hz1).mpr
      field_simp [hc]
      dsimp [Q]
      push_cast
      linear_combination -(eta q)^2*(eta_quadratic q)
    apply (hasSum_nat_add_iff' 1).mp
    have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left ((-(Q:ℂ))*((eta q)⁻¹)^2)
    rw [heq] at hg
    convert hg using 1
    · ext n
      simp only [d,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,Int.cast_neg]
      ring
    · simp [d]

/-- The complete lower vertical family in the classification interface. -/
theorem lower_vertical_separator {h : ℕ} {q : ℤ} (hq : 5 ≤ q)
    (hl : q*(q-1)+1 ≤ (h:ℤ)) (hu : (h:ℤ) ≤ q^2-3) :
    Classification.HasCoreSeparator (h:ℤ) := by
  have hq3 : 3 ≤ q := by omega
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq3
  have hh : 1 ≤ h := by
    have : (1:ℤ) ≤ h := by nlinarith
    exact_mod_cast this
  have hur : (h:ℝ) ≤ (q:ℝ)^2-3 := by exact_mod_cast hu
  let U : Set ℂ := {c | cut q < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : Disjoint (frontier U) (coreClosure (h:ℤ)) := by
    apply Set.disjoint_left.mpr
    intro c hc
    have hx := frontier_lt_subset_eq continuous_const Complex.continuous_re hc
    exact cut_not_mem_core hh hq3 hur hx.symm
  refine ⟨U,hU,hf,eta q,1,eta_mem_core hq3 hl,?_,?_,?_⟩
  · exact cut_lt_add_half hqr
  · exact GeometricInputs.unit_circle_subset_coreClosure (by exact_mod_cast hh) (by simp)
  · change ¬ cut q < (1:ℂ).re
    simpa only [Complex.one_re] using not_lt_of_ge (le_of_lt (cut_gt_one hqr))

/-- Integer heights and parameters, exactly matching SeparatorCoverage.vertical. -/
theorem vertical_family (h q : ℤ) (hq : 5 ≤ q)
    (hl : q*(q-1)+1 ≤ h) (hu : h ≤ q^2-3) : Classification.HasCoreSeparator h := by
  have hh : 0 ≤ h := by nlinarith
  have hc : (h.toNat:ℤ)=h := Int.toNat_of_nonneg hh
  have he := lower_vertical_separator (h := h.toNat) hq (hc ▸ hl) (hc ▸ hu)
  simpa only [hc] using he

end ArithmeticTopology.UniformVerticalSeparator
