import ArithmeticTopology.CylinderCarriers

/-! Nonreal support addresses force coordinate rigidity. Pairing consecutive
powers will avoid any rational/irrational argument dichotomy. -/
noncomputable section
open Set Metric Filter Finset
open scoped Topology
namespace ArithmeticTopology.SupportFace
open ActualAttractor

/-- An actual alphabet address on the upper horizontal support line. -/
def IsUpperAddress {h : ℕ} (z : ℂ) (a : Address h) : Prop :=
  ∀ b : Address h, (addressValue h z b).im ≤ (addressValue h z a).im

private theorem digit_abs_le (h : ℕ) (i : Fin (h+1)) : |digit h i| ≤ (h : ℤ) := by
  have hi : (i.val : ℤ) ≤ h := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℤ) ≤ i.val := by positivity
  apply abs_le.mpr
  dsimp [digit]
  constructor <;> omega

private theorem address_summable {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1) (a : Address h) :
    Summable (fun k : ℕ => (digit h (a k) : ℂ)*z^k) := by
  apply Summable.of_norm_bounded _
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (h : ℝ))
  intro k
  rw [norm_mul, Complex.norm_intCast, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) k)
  exact_mod_cast digit_abs_le h (a k)

private theorem address_update {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (a : Address h) (k : ℕ) (i : Fin (h+1)) :
    addressValue h z (Function.update a k i) - addressValue h z a =
      ((digit h i : ℂ) - digit h (a k))*z^k := by
  unfold addressValue
  rw [← (address_summable hz (Function.update a k i)).tsum_sub (address_summable hz a)]
  rw [tsum_eq_single k]
  · simp only [Function.update_self]
    ring
  · intro n hn
    simp [Function.update_of_ne hn]

/-- At a nonhorizontal power, all support addresses have the same digit. This
is forced by actual one-coordinate address variations, without assuming a
support-face description. -/
theorem support_digit_eq_of_nonreal_power {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    {a b : Address h} (ha : IsUpperAddress z a) (hb : IsUpperAddress z b)
    {k : ℕ} (hk : (z^k).im ≠ 0) : digit h (a k) = digit h (b k) := by
  have hA := ha (Function.update a k (b k))
  have hB := hb (Function.update b k (a k))
  have eA := congrArg Complex.im (address_update hz a k (b k))
  have eB := congrArg Complex.im (address_update hz b k (a k))
  simp only [Complex.sub_im, Complex.mul_im, Complex.sub_re,
    Complex.intCast_re, Complex.intCast_im, sub_self, zero_mul, add_zero] at eA eB
  have he : ((digit h (a k) : ℝ) - digit h (b k)) * (z^k).im = 0 := by
    nlinarith
  have hd := (mul_eq_zero.mp he).resolve_right hk
  exact_mod_cast sub_eq_zero.mp hd

/-- Two consecutive powers of a nonreal number cannot both be real. -/
theorem nonreal_consecutive_power {z : ℂ} (hz : z.im ≠ 0) (k : ℕ)
    (hk : (z^k).im = 0) : (z^(k+1)).im ≠ 0 := by
  have hz0 : z ≠ 0 := by intro he; exact hz (by simp [he])
  have hkre : (z^k).re ≠ 0 := by
    intro he
    have hpow : z^k = 0 := Complex.ext he hk
    exact pow_ne_zero k hz0 hpow
  rw [pow_succ, Complex.mul_im, hk, zero_mul, add_zero]
  exact mul_ne_zero hkre hz

private theorem difference_term_bound {h : ℕ} (z : ℂ) (a b : Address h) (k : ℕ) :
    ‖((digit h (a k) : ℂ) - digit h (b k))*z^k‖ ≤ (2*(h : ℝ))*‖z‖^k := by
  have hA : ‖(digit h (a k) : ℂ)‖ ≤ (h : ℝ) := by
    rw [Complex.norm_intCast]; exact_mod_cast digit_abs_le h (a k)
  have hB : ‖(digit h (b k) : ℂ)‖ ≤ (h : ℝ) := by
    rw [Complex.norm_intCast]; exact_mod_cast digit_abs_le h (b k)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg z) k)
  have he := norm_sub_le (digit h (a k) : ℂ) (digit h (b k) : ℂ)
  linarith

/-- The nonreal upper support face has uniformly short tails after its freely
chosen first digit. Pairing successive powers gives the square-radius bound
without a rational/irrational angle split. -/
theorem support_tail_diameter_bound {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    (him : z.im ≠ 0) {a b : Address h}
    (ha : IsUpperAddress z a) (hb : IsUpperAddress z b) :
    ‖(addressValue h z a - (digit h (a 0) : ℂ)) -
      (addressValue h z b - (digit h (b 0) : ℂ))‖ ≤
      2*(h : ℝ)*‖z‖^2/(1-‖z‖^2) := by
  let f : ℕ → ℂ := fun k => ((digit h (a k) : ℂ) - digit h (b k))*z^k
  let tail : ℕ → ℂ := fun k => f (k+2)
  have hf : Summable f := by
    simpa only [f, sub_mul] using (address_summable hz a).sub (address_summable hz b)
  have ht : Summable tail := hf.comp_injective (fun x y hxy => Nat.add_right_cancel hxy)
  have heven : Summable (fun k => tail (2*k)) := ht.comp_injective (fun x y hxy => by omega)
  have hodd : Summable (fun k => tail (2*k+1)) := ht.comp_injective (fun x y hxy => by omega)
  have hpair (k : ℕ) : ‖tail (2*k) + tail (2*k+1)‖ ≤
      (2*(h : ℝ))*‖z‖^(2*k+2) := by
    by_cases hk : (z^(2*k+2)).im = 0
    · have heq := support_digit_eq_of_nonreal_power hz ha hb
        (nonreal_consecutive_power him (2*k+2) hk)
      have hzero : tail (2*k+1) = 0 := by
        dsimp [tail, f]
        rw [show 2*k+1+2 = (2*k+2)+1 by omega, heq]
        simp
      rw [hzero, add_zero]
      exact difference_term_bound z a b (2*k+2)
    · have heq := support_digit_eq_of_nonreal_power hz ha hb hk
      have hzero : tail (2*k) = 0 := by dsimp [tail, f]; rw [heq]; simp
      rw [hzero, zero_add]
      have hp : ‖z‖^(2*k+1+2) ≤ ‖z‖^(2*k+2) := by
        rw [show 2*k+1+2 = (2*k+2)+1 by omega, pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg z) _) hz.le
      exact (difference_term_bound z a b (2*k+1+2)).trans
        (mul_le_mul_of_nonneg_left hp (by positivity))
  have hr2 : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  have hmajor := (hasSum_geometric_of_lt_one (sq_nonneg ‖z‖) hr2).mul_left
    (2*(h : ℝ)*‖z‖^2)
  have hbound : ‖∑' k, (tail (2*k)+tail (2*k+1))‖ ≤
      2*(h : ℝ)*‖z‖^2/(1-‖z‖^2) := by
    apply tsum_of_norm_bounded (by simpa only [div_eq_mul_inv] using hmajor)
    intro k
    have hp : (2*(h : ℝ))*‖z‖^(2*k+2) =
        (2*(h : ℝ)*‖z‖^2)*(‖z‖^2)^k := by
      rw [pow_add, pow_mul]
      ring
    exact (hpair k).trans_eq hp
  rw [heven.tsum_add hodd, tsum_even_add_odd heven hodd] at hbound
  have hsum : (∑' k, f k) = addressValue h z a - addressValue h z b := by
    simpa only [f, sub_mul, addressValue] using
      ((address_summable hz a).tsum_sub (address_summable hz b))
  have hfirst : digit h (a 1) = digit h (b 1) :=
    support_digit_eq_of_nonreal_power hz ha hb (by simpa using him)
  have hsum2 : (∑ k ∈ range 2, f k) = (digit h (a 0) : ℂ) - digit h (b 0) := by
    simp [sum_range_succ, f, hfirst]
  have hdecomp := hf.sum_add_tsum_nat_add 2
  rw [hsum2, hsum] at hdecomp
  have hid : (∑' k, tail k) =
      (addressValue h z a - (digit h (a 0) : ℂ)) -
        (addressValue h z b - (digit h (b 0) : ℂ)) := by
    change (∑' k, f (k+2)) = _
    linear_combination hdecomp
  rwa [hid] at hbound

private theorem upper_update_first {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1)
    {a : Address h} (ha : IsUpperAddress z a) (i : Fin (h+1)) :
    IsUpperAddress z (Function.update a 0 i) := by
  have he := congrArg Complex.im (address_update hz a 0 i)
  simp only [pow_zero, mul_one, Complex.sub_im, Complex.intCast_im, sub_self] at he
  intro b
  rw [sub_eq_zero.mp he]
  exact ha b

private theorem exists_min_upper_address {h : ℕ} {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ a : Address h, IsUpperAddress z a ∧
      ∀ b : Address h, IsUpperAddress z b →
        (addressValue h z a).re ≤ (addressValue h z b).re := by
  have hclosed : IsClosed {a : Address h | IsUpperAddress z a} := by
    simp only [IsUpperAddress, Set.setOf_forall]
    apply isClosed_iInter
    intro b
    exact isClosed_le continuous_const
      (Complex.continuous_im.comp (addressValue_continuous hz))
  have hnonempty : {a : Address h | IsUpperAddress z a}.Nonempty := by
    obtain ⟨x, hx, hmax⟩ := (attractor_isCompact hz).exists_isMaxOn
      (attractor_nonempty h z) Complex.continuous_im.continuousOn
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a, fun b => hmax ⟨b,rfl⟩⟩
  exact hclosed.isCompact.exists_isMinOn hnonempty
    (Complex.continuous_re.comp (addressValue_continuous hz)).continuousOn

/-- Above the annular threshold, the upper support line of the actual attractor
has a genuine horizontal gap between two actual points. This supplies the
support-face obstruction using only paired powers, without an angle dichotomy. -/
theorem actual_upper_support_gap {h : ℕ} (hh : 1 ≤ h) {z : ℂ}
    (hz : ‖z‖ < 1) (him : z.im ≠ 0)
    (hsmall : ((h : ℝ)+1)*‖z‖^2 < 1) :
    ∃ x : ℂ, x ∈ attractor h z ∧ x+2 ∈ attractor h z ∧
      (∀ y ∈ attractor h z, y.im ≤ x.im) ∧
      ∃ t : ℝ, 0 < t ∧ t < 2 ∧ x+(t : ℂ) ∉ attractor h z := by
  obtain ⟨a, ha, hmin⟩ := exists_min_upper_address hz
  have ha0 : a 0 = 0 := by
    have hmin' := hmin (Function.update a 0 0) (upper_update_first hz ha 0)
    have he := congrArg Complex.re (address_update hz a 0 0)
    norm_num [digit] at he
    have hn : (0 : ℝ) ≤ ((a 0).val : ℝ) := by positivity
    have hv : ((a 0).val : ℝ) = 0 := by linarith
    exact Fin.ext (Nat.cast_eq_zero.mp hv)
  have htwo : addressValue h z a + 2 ∈ attractor h z := by
    refine ⟨Function.update a 0 ⟨1,by omega⟩, ?_⟩
    have he := address_update hz a 0 ⟨1,by omega⟩
    simp [ha0,digit] at he
    linear_combination he
  have hr2 : ‖z‖^2 < 1 := by nlinarith [norm_nonneg z]
  have hden : 0 < 1-‖z‖^2 := by linarith
  let B : ℝ := 2*(h : ℝ)*‖z‖^2/(1-‖z‖^2)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB2 : B < 2 := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  let t : ℝ := (B+2)/2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht2 : t < 2 := by dsimp [t]; linarith
  have hBt : B < t := by dsimp [t]; linarith
  refine ⟨addressValue h z a, ⟨a,rfl⟩, htwo, ?_, t, ht0, ht2, ?_⟩
  · rintro y ⟨b,rfl⟩
    exact ha b
  · rintro ⟨b,hbvalue⟩
    have hb : IsUpperAddress z b := by
      intro d
      rw [hbvalue]
      simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using ha d
    by_cases hb0 : b 0 = 0
    · have hdiam := support_tail_diameter_bound hz him hb ha
      have he : (addressValue h z b - (digit h (b 0) : ℂ)) -
          (addressValue h z a - (digit h (a 0) : ℂ)) = (t : ℂ) := by
        rw [hbvalue,ha0,hb0]
        ring
      rw [he] at hdiam
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hdiam
      exact (not_le_of_gt hBt) hdiam
    · have hi : 1 ≤ (b 0).val := by
        have hn : (b 0).val ≠ 0 := by
          intro he
          exact hb0 (Fin.ext he)
        omega
      have hiR : (1 : ℝ) ≤ (b 0).val := by exact_mod_cast hi
      have hmin' := hmin (Function.update b 0 0) (upper_update_first hz hb 0)
      have he := congrArg Complex.re (address_update hz b 0 0)
      rw [hbvalue] at he
      norm_num [digit] at he
      linarith

end ArithmeticTopology.SupportFace
#print axioms ArithmeticTopology.SupportFace.support_digit_eq_of_nonreal_power
#print axioms ArithmeticTopology.SupportFace.nonreal_consecutive_power

#print axioms ArithmeticTopology.SupportFace.support_tail_diameter_bound

#print axioms ArithmeticTopology.SupportFace.actual_upper_support_gap
