import ArithmeticTopology.FinitePrefixExclusion

/-! Sharp imaginary support bounds for the actual bounded-digit tail set.
These preserve the factor |Im c| needed to exclude real core contacts. -/

noncomputable section
namespace ArithmeticTopology.SupportCoordinateBounds
open FinitePrefixExclusion

/-- The imaginary part of a power retains a factor of the parameter's
imaginary part, rather than merely its absolute complex norm. -/
theorem abs_im_pow_succ_le (z : ℂ) (n : ℕ) :
    |(z^(n+1)).im| ≤ (n+1 : ℝ)* |z.im| *‖z‖^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one]
    rw [pow_succ, Complex.mul_im]
    calc
      |(z^(n+1)).re*z.im+(z^(n+1)).im*z.re| ≤
          |(z^(n+1)).re*z.im| +|(z^(n+1)).im*z.re| := abs_add _ _
      _ = |(z^(n+1)).re| * |z.im| +|(z^(n+1)).im| * |z.re| := by rw [abs_mul,abs_mul]
      _ ≤ ‖z^(n+1)‖* |z.im| +((n+1 : ℝ)* |z.im| *‖z‖^n)*‖z‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg _))
          (mul_le_mul ih (Complex.abs_re_le_norm z) (abs_nonneg _) (by positivity))
      _ = (n+1+1 : ℝ)* |z.im| *‖z‖^(n+1) := by rw [norm_pow,pow_succ]; ring

/-- Power-zero tails are the manuscript's actual digit set T_h(c). -/
def tailValue {h : ℕ} (c : ℂ) (a : Address h) : ℂ :=
  ∑' n : ℕ, ((a n).val : ℂ)*(c⁻¹)^n

theorem tail_summable {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (a : Address h) :
    Summable (fun n : ℕ => ((a n).val : ℂ)*(c⁻¹)^n) := by
  have hq : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  apply Summable.of_norm_bounded (fun n : ℕ => (h : ℝ)*‖c⁻¹‖^n)
    ((summable_geometric_of_lt_one (norm_nonneg c⁻¹) hq).mul_left (h : ℝ))
  intro n
  rw [norm_mul,norm_pow,Complex.norm_intCast]
  have hd : |((a n).val : ℝ)| ≤ (h : ℝ) := by exact_mod_cast MonicRootSeries.digit_abs_le (a n)
  exact mul_le_mul_of_nonneg_right hd (pow_nonneg (norm_nonneg _) _)

/-- Exact head-tail identity for the marked inverse dynamics. -/
theorem tailValue_next {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (a : Address h) :
    tailValue c (fun n => a (n+1)) = c*(tailValue c a-((a 0).val : ℂ)) := by
  have hc0 : c ≠ 0 := by intro he; norm_num [he] at hc
  have hs := (tail_summable hc a).tsum_eq_zero_add
  simp only [pow_zero,mul_one] at hs
  change tailValue c a = ((a 0).val : ℂ)+
    ∑' n : ℕ, ((a (n+1)).val : ℂ)*(c⁻¹)^(n+1) at hs
  have ht : (∑' n : ℕ, ((a (n+1)).val : ℂ)*(c⁻¹)^(n+1)) =
      tailValue c (fun n => a (n+1))*c⁻¹ := by
    rw [tailValue, ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [pow_succ]; ring
  rw [ht] at hs
  rw [hs]
  field_simp
  ring

/-- The initial normalized series value one is the marked tail value c. -/
theorem tailValue_eq_mul_seriesValue {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (a : Address h) :
    tailValue c a = c*seriesValue c a := by
  have hc0 : c ≠ 0 := by intro he; norm_num [he] at hc
  rw [seriesValue, ← tsum_mul_left]
  unfold tailValue
  apply tsum_congr
  intro n
  rw [pow_succ]
  field_simp
  ring

/-- Every marked tail obeys the sharp imaginary support estimate. -/
theorem abs_im_tailValue_le {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (a : Address h) :
    |(tailValue c a).im| ≤ (h : ℝ)* |c.im|/(‖c‖-1)^2 := by
  let q : ℝ := ‖c⁻¹‖
  have hq0 : 0 ≤ q := norm_nonneg _
  have hq1 : q < 1 := by dsimp [q]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have hsum := hasSum_coe_mul_geometric_of_norm_lt_one (r := q) (by simpa [Real.norm_eq_abs,abs_of_nonneg hq0] using hq1)
  have hsum' := hsum.mul_left ((h : ℝ)* |c.im| *q)
  have hterm (n : ℕ) :
      |(((a n).val : ℂ)*(c⁻¹)^n).im| ≤ ((h : ℝ)* |c.im| *q)*((n : ℝ)*q^n) := by
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_add, Nat.cast_one]
      have hi := abs_im_pow_succ_le c⁻¹ n
      have hc0 : ‖c‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc)
      have hinv : |(c⁻¹).im| = |c.im| *q^2 := by
        rw [Complex.inv_im, abs_div, abs_neg, ← Complex.sq_norm]
        rw [abs_of_nonneg (sq_nonneg ‖c‖)]
        dsimp [q]
        rw [norm_inv]
        field_simp
      have hd : |((a (n+1)).val : ℝ)| ≤ (h : ℝ) := by
        exact_mod_cast MonicRootSeries.digit_abs_le (a (n+1))
      simp only [Complex.mul_im,Complex.intCast_re,Complex.intCast_im,zero_mul,add_zero,abs_mul]
      calc
        |((a (n+1)).val : ℝ)| * |((c⁻¹)^(n+1)).im| ≤
            (h : ℝ)*((n+1 : ℝ)* |(c⁻¹).im| *‖c⁻¹‖^n) :=
          mul_le_mul hd hi (abs_nonneg _) (Nat.cast_nonneg h)
        _ = ((h : ℝ)* |c.im| *q)*((n+1 : ℝ)*q^(n+1)) := by
          rw [hinv]; change (h : ℝ)*((n+1 : ℝ)*(|c.im| *q^2)*q^n) = _
          rw [pow_succ]; ring
  have hb : |(tailValue c a).im| ≤ ((h : ℝ)* |c.im| *q)*(q/(1-q)^2) := by
    rw [tailValue, Complex.im_tsum (tail_summable hc a)]
    have hh := tsum_of_norm_bounded (f := fun n : ℕ => (((a n).val : ℂ)*(c⁻¹)^n).im)
      hsum' (fun n => by simpa only [Real.norm_eq_abs] using hterm n)
    simpa only [Real.norm_eq_abs] using hh
  have hn : ‖c‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc)
  have hd : ‖c‖-1 ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  convert hb using 1
  dsimp [q]
  rw [norm_inv]
  field_simp
  ring

/-- Continuous-support coordinates, when the parameter is nonreal. -/
def state (c z : ℂ) : ℝ × ℝ := ((c*z).im/c.im,z.im/c.im)

def step (c : ℂ) (d : ℤ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (2*c.re*(s.1-(d : ℝ))-(c.re^2+c.im^2)*s.2,s.1-(d : ℝ))

theorem state_next (c z : ℂ) (d : ℤ) (hi : c.im ≠ 0) :
    state c (c*(z-(d : ℂ))) = step c d (state c z) := by
  ext <;> simp [state,step,Complex.mul_re,Complex.mul_im] <;> field_simp <;> ring

theorem state_initial (c : ℂ) (hi : c.im ≠ 0) : state c c = (2*c.re,1) := by
  apply Prod.ext
  · simp [state,Complex.mul_im]
    field_simp
    ring
  · simp [state,hi]

/-- The exact V bound for every genuine tail. -/
theorem state_v_bound {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (hi : c.im ≠ 0)
    (a : Address h) : |(state c (tailValue c a)).2| ≤ (h : ℝ)/(‖c‖-1)^2 := by
  change |(tailValue c a).im/c.im| ≤ _
  rw [abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hi)).mpr
  convert abs_im_tailValue_le hc a using 1
  ring

/-- The exact S bound follows from a genuine next tail and the first digit. -/
theorem state_s_bound {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (hi : c.im ≠ 0)
    (a : Address h) : |(state c (tailValue c a)).1| ≤ (h : ℝ)+(h : ℝ)/(‖c‖-1)^2 := by
  have he : (state c (tailValue c a)).1 = ((a 0).val : ℝ)+
      (state c (tailValue c (fun n => a (n+1)))).2 := by
    rw [tailValue_next hc a]
    simp [state,Complex.mul_im]
    field_simp
    ring
  rw [he]
  apply (abs_add _ _).trans
  apply add_le_add _ (state_v_bound hc hi (fun n => a (n+1)))
  exact_mod_cast MonicRootSeries.digit_abs_le (a 0)

/-- Polynomial support inequalities on every genuine tail, in the exact
coordinates used by the finite separator certificates. -/
theorem state_coarse_bounds {h : ℕ} {c : ℂ} (hx : 1 < c.re) (hi : c.im ≠ 0)
    (a : Address h) :
    |(state c (tailValue c a)).2| *(c.re-1)^2 ≤ (h : ℝ) ∧
    |(state c (tailValue c a)).1| *(c.re-1)^2 ≤ (h : ℝ)*((c.re-1)^2+1) := by
  have hc : 1 < ‖c‖ := hx.trans_le (Complex.re_le_norm c)
  have hH : 0 < (c.re-1)^2 := sq_pos_of_pos (sub_pos.mpr hx)
  have hden : (h : ℝ)/(‖c‖-1)^2 ≤ (h : ℝ)/(c.re-1)^2 := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg h) hH
    nlinarith [Complex.re_le_norm c]
  constructor
  · exact (le_div_iff₀ hH).mp ((state_v_bound hc hi a).trans hden)
  · apply (le_div_iff₀ hH).mp
    have hs := (state_s_bound hc hi a).trans (add_le_add_left hden (h : ℝ))
    convert hs using 1
    field_simp
    ring

end ArithmeticTopology.SupportCoordinateBounds

#print axioms ArithmeticTopology.SupportCoordinateBounds.abs_im_tailValue_le

#print axioms ArithmeticTopology.SupportCoordinateBounds.state_coarse_bounds
