import ArithmeticTopology.RootSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Explicit nonreal roots of the polynomials arising in double-zero scaling. -/
noncomputable section
open Set Filter Metric
open scoped Topology
namespace ArithmeticTopology.LimitPolynomialRoots

private theorem polar_power (r θ : ℝ) (n : ℕ) :
    ((r : ℂ)*Complex.exp ((θ : ℂ)*Complex.I))^n =
      (r^n : ℝ)*Complex.exp (((n : ℂ)*(θ : ℂ))*Complex.I) := by
  rw [mul_pow,← Complex.ofReal_pow,← Complex.exp_nat_mul]
  congr 2
  ring

private theorem polar_im_pos {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ)
    (hπ : θ < Real.pi) :
    0 < ((r : ℂ)*Complex.exp ((θ : ℂ)*Complex.I)).im := by
  simpa [Complex.mul_im,Complex.exp_im] using
    mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ hπ)

/-- A negative real number has a root in the upper half-plane at every
integer degree at least two. -/
theorem negative_real_nonreal_root {a : ℝ} (ha : a < 0) {n : ℕ} (hn : 2 ≤ n) :
    ∃ z : ℂ, 0 < z.im ∧ z^n = (a : ℂ) := by
  let r : ℝ := (-a)^((n : ℝ)⁻¹)
  let θ : ℝ := Real.pi/(n : ℝ)
  have hn0 : n ≠ 0 := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn1 : (1:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hp : r^n = -a := Real.rpow_inv_natCast_pow (by linarith) hn0
  have hθ : 0 < θ := div_pos Real.pi_pos hnR
  have hθπ : θ < Real.pi := by
    apply (div_lt_iff₀ hnR).mpr
    nlinarith [Real.pi_pos]
  refine ⟨(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I),polar_im_pos hr hθ hθπ,?_⟩
  rw [polar_power,hp]
  have he : (n:ℂ)*(θ:ℂ) = (Real.pi:ℂ) := by
    have hreal : (n:ℝ)*θ = Real.pi := by dsimp [θ]; field_simp
    exact_mod_cast hreal
  rw [he,Complex.exp_pi_mul_I]
  simp

/-- A positive real number has a nonreal root at every integer degree at
least three. The chosen argument is 2π/n. -/
theorem positive_real_nonreal_root {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 3 ≤ n) :
    ∃ z : ℂ, 0 < z.im ∧ z^n = (a : ℂ) := by
  let r : ℝ := a^((n : ℝ)⁻¹)
  let θ : ℝ := (2*Real.pi)/(n : ℝ)
  have hn0 : n ≠ 0 := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn2 : (2:ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  have hp : r^n = a := Real.rpow_inv_natCast_pow ha.le hn0
  have hθ : 0 < θ := div_pos (by positivity) hnR
  have hθπ : θ < Real.pi := by
    apply (div_lt_iff₀ hnR).mpr
    nlinarith [Real.pi_pos]
  refine ⟨(r:ℂ)*Complex.exp ((θ:ℂ)*Complex.I),polar_im_pos hr hθ hθπ,?_⟩
  rw [polar_power,hp]
  have he : (n:ℂ)*(θ:ℂ) = 2*(Real.pi:ℂ) := by
    have hreal : (n:ℝ)*θ = 2*Real.pi := by dsimp [θ]; field_simp
    exact_mod_cast hreal
  rw [he,Complex.exp_two_pi_mul_I,mul_one]

/-- At multiplicity at least three either nonzero real perturbation sign
produces a nonreal root of the limiting polynomial. -/
theorem higher_limit_nonreal_root {b ε : ℝ} (hb : b ≠ 0) (hε : ε ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) :
    ∃ z : ℂ, 0 < z.im ∧ (b:ℂ)*z^n+(ε:ℂ) = 0 := by
  have ha : -ε/b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hε) hb
  have hz : ∃ z : ℂ, 0 < z.im ∧ z^n = ((-ε/b : ℝ):ℂ) := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact negative_real_nonreal_root h (by omega)
    · exact positive_real_nonreal_root h hn
  obtain ⟨z,hzi,hz⟩ := hz
  refine ⟨z,hzi,?_⟩
  rw [hz]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hb]
  ring

/-- At multiplicity two the perturbation with the same sign as the leading
real coefficient produces a nonreal root. -/
theorem quadratic_limit_nonreal_root {b ε : ℝ} (h : 0 < b*ε) :
    ∃ z : ℂ, 0 < z.im ∧ (b:ℂ)*z^2+(ε:ℂ) = 0 := by
  have hb : b ≠ 0 := by intro he; simp [he] at h
  have ha : -ε/b < 0 := by
    rcases lt_or_gt_of_ne hb with hb | hb
    · have hε : ε < 0 := by nlinarith
      exact div_neg_of_pos_of_neg (by linarith) hb
    · have hε : 0 < ε := by nlinarith
      exact div_neg_of_neg_of_pos (by linarith) hb
  obtain ⟨z,hzi,hz⟩ := negative_real_nonreal_root ha (by decide : 2≤2)
  refine ⟨z,hzi,?_⟩
  rw [hz]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hb]
  ring

/-- At every multiplicity at least two, some fixed unit perturbation sign
has a nonreal limiting root, even for an arbitrary complex leading coefficient. -/
theorem exists_good_sign {b : ℂ} (hb : b ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      ∃ z : ℂ, z.im ≠ 0 ∧ b*z^n+(ε:ℂ) = 0 := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨w,hwp⟩ := IsAlgClosed.exists_pow_nat_eq (b⁻¹) (show 0<n by omega)
  have hw0 : w ≠ 0 := by
    intro he
    rw [he,zero_pow hn0] at hwp
    exact (inv_ne_zero hb) hwp.symm
  by_cases hwi : w.im = 0
  · obtain ⟨ζ,hζi,hζp⟩ := negative_real_nonreal_root (by norm_num : (-1:ℝ)<0) hn
    have hwr : w.re ≠ 0 := by
      intro hwr
      apply hw0
      apply Complex.ext <;> simpa using ‹_›
    refine ⟨1,Or.inl rfl,ζ*w,?_,?_⟩
    · simpa [Complex.mul_im,hwi] using mul_ne_zero hζi.ne' hwr
    · rw [mul_pow,hζp,hwp]
      push_cast
      field_simp
  · refine ⟨-1,Or.inr rfl,w,hwi,?_⟩
    rw [hwp]
    simp [hb]

/-- An entire nonzero function admits a zero-free boundary circle around any
nonreal point, with the whole closed disk staying nonreal. -/
theorem entire_nonreal_isolating_disk {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) {z : ℂ} (hz : z.im ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, r < ε ∧
      (∀ w ∈ closedBall z r, w.im ≠ 0) ∧
      ∀ w ∈ sphere z r, f w ≠ 0 := by
  have ha := hf.differentiableOn.analyticOnNhd (s := (univ : Set ℂ)) isOpen_univ
  have hne : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
    rcases (ha z (mem_univ z)).eventually_eq_zero_or_eventually_ne_zero with he | hn
    · have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ z) he
      exact False.elim (hf0 (hall (mem_univ (0:ℂ))))
    · exact hn
  have hpunct : ∀ᶠ w in 𝓝 z, w ≠ z → f w ≠ 0 := by
    simpa using eventually_nhdsWithin_iff.mp hne
  obtain ⟨η,hη,hlocal⟩ := Metric.eventually_nhds_iff.mp hpunct
  have hzim : 0 < |z.im| := abs_pos.mpr hz
  let r : ℝ := min (η/2) (min (|z.im|/2) (ε/2))
  have hr : 0 < r := lt_min (half_pos hη) (lt_min (half_pos hzim) (half_pos hε))
  have hrη : r < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hrz : r < |z.im| :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hzim)
  have hrε : r < ε :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
  refine ⟨r,hr,hrε,?_,?_⟩
  · intro w hw
    have hab : |w.im-z.im| ≤ r := by
      simpa only [Complex.sub_im] using
        (Complex.abs_im_le_norm (w-z)).trans (show ‖w-z‖ ≤ r from hw)
    intro hwi
    simp only [hwi,zero_sub,abs_neg] at hab
    exact (not_le_of_gt hrz) hab
  · intro w hw
    exact hlocal ((sphere_subset_closedBall hw).trans_lt hrη)
      (ne_of_mem_sphere hw hr.ne')

end ArithmeticTopology.LimitPolynomialRoots
#print axioms ArithmeticTopology.LimitPolynomialRoots.negative_real_nonreal_root
#print axioms ArithmeticTopology.LimitPolynomialRoots.positive_real_nonreal_root
#print axioms ArithmeticTopology.LimitPolynomialRoots.higher_limit_nonreal_root
#print axioms ArithmeticTopology.LimitPolynomialRoots.quadratic_limit_nonreal_root
#print axioms ArithmeticTopology.LimitPolynomialRoots.exists_good_sign
#print axioms ArithmeticTopology.LimitPolynomialRoots.entire_nonreal_isolating_disk
