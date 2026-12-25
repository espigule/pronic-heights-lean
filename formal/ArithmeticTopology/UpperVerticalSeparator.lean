import ArithmeticTopology.UniformVerticalSeparator

/-! The upper vertical block has a direct nonreal digit-series witness. -/

noncomputable section
open Set
namespace ArithmeticTopology.UpperVerticalSeparator
open UniformVerticalSeparator CorePrefixExclusion

def witness (q : ℤ) : ℂ := ⟨(q:ℝ)+1,1⟩

theorem witness_norm_gt_one {q : ℤ} (hq : 3 ≤ q) : 1 < ‖witness q‖ := by
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hr := Complex.re_le_norm (witness q)
  change (q:ℝ)+1 ≤ ‖witness q‖ at hr
  linarith

theorem witness_quadratic (q : ℤ) :
    (witness q)^2-(2*(q:ℂ)+2)*(witness q)+((q:ℂ)^2+2*q+2)=0 := by
  apply Complex.ext <;> norm_num [witness,pow_two,Complex.mul_re,Complex.mul_im] <;> ring

/-- The upper witness uses the address 2q+1,-(q²+1),-(q²+1),... . -/
theorem witness_mem_core {h : ℕ} {q : ℤ} (hq : 3 ≤ q)
    (hl : q^2+1 ≤ (h:ℤ)) : witness q ∈ coreClosure (h:ℤ) := by
  have hh : 1 ≤ h := by
    have : (1:ℤ) ≤ h := by nlinarith [sq_nonneg q]
    exact_mod_cast this
  apply GeometricInputs.nonreal_rootClosure_mem_core _ (by norm_num [witness])
  apply (Annulus.exterior_rootClosure_iff_hasSum_digits hh (witness_norm_gt_one hq)).mpr
  let Q : ℤ := q^2+1
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hQh : Q ≤ (h:ℤ) := hl
  have hhead : |2*q+1| ≤ (h:ℤ) := by rw [abs_of_nonneg (by omega : 0 ≤ 2*q+1)]; nlinarith
  let d : ℕ → ℤ := fun n => if n=0 then 2*q+1 else -Q
  refine ⟨d,?_,?_⟩
  · intro n
    dsimp [d]
    split_ifs
    · exact hhead
    · simpa only [abs_neg,abs_of_nonneg hQ0] using hQh
  · have hc : witness q ≠ 0 := ne_zero_of_norm_ne_zero (by linarith [witness_norm_gt_one hq])
    have hc1 : witness q ≠ 1 := by
      intro he
      have hn := witness_norm_gt_one hq
      simp only [he,norm_one,lt_self_iff_false] at hn
    have hz : ‖(witness q)⁻¹‖ < 1 := by
      rw [norm_inv]
      exact (inv_lt_one₀ (by linarith [witness_norm_gt_one hq])).mpr (witness_norm_gt_one hq)
    have heq : (-(Q:ℂ)) * ((witness q)⁻¹)^2 * (1-(witness q)⁻¹)⁻¹ =
        1-(2*(q:ℂ)+1)*(witness q)⁻¹ := by
      have hz1 : (1:ℂ)-(witness q)⁻¹ ≠ 0 := by
        intro he
        have hi : (witness q)⁻¹=1 := by linear_combination -he
        exact hc1 (inv_eq_one.mp hi)
      rw [← div_eq_mul_inv]
      apply (div_eq_iff hz1).mpr
      field_simp [hc]
      dsimp [Q]
      push_cast
      linear_combination -(witness q)^2*(witness_quadratic q)
    apply (hasSum_nat_add_iff' 1).mp
    have hg := (hasSum_geometric_of_norm_lt_one hz).mul_left ((-(Q:ℂ))*((witness q)⁻¹)^2)
    rw [heq] at hg
    convert hg using 1
    · ext n
      simp only [d,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,Int.cast_neg]
      ring
    · simp [d]

theorem upper_cut_not_mem_core {h : ℕ} (hh : 1 ≤ h) {q : ℤ} (hq : 5 ≤ q)
    (hu : (h:ℤ) ≤ q^2+q-3) {c : ℂ} (hc : c.re=cut ((q:ℝ)+1/2)) :
    c ∉ coreClosure (h:ℤ) := by
  have hqr : (5:ℝ) ≤ q := by exact_mod_cast hq
  have ha : (3:ℝ) ≤ (q:ℝ)+1/2 := by linarith
  have hur : (h:ℝ) ≤ (q:ℝ)^2+q-3 := by exact_mod_cast hu
  obtain ⟨hA,hB⟩ := cut_margins ha (show (h:ℝ) ≤ ((q:ℝ)+1/2)^2-3 by nlinarith)
  have hk : ((2*q:ℤ):ℝ) = 2*((q:ℝ)+1/2)-1 := by push_cast; ring
  apply escapes_not_mem_core hh (hc ▸ cut_gt_one ha)
  apply vertical_escape_of_margins (k := 2*q) (cut_gt_one ha) _ _ hc
  · simpa [hk] using hA
  · convert hB using 1
    rw [hk]
    ring

/-- The complete upper vertical block, with no real-endpoint or density input. -/
theorem upper_vertical_separator {h : ℕ} {q : ℤ} (hq : 5 ≤ q)
    (hl : q^2+1 ≤ (h:ℤ)) (hu : (h:ℤ) ≤ q^2+q-3) :
    Classification.HasCoreSeparator (h:ℤ) := by
  have hq3 : 3 ≤ q := by omega
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq3
  have ha : (3:ℝ) ≤ (q:ℝ)+1/2 := by linarith
  have hh : 1 ≤ h := by
    have : (1:ℤ) ≤ h := by nlinarith [sq_nonneg q]
    exact_mod_cast this
  let U : Set ℂ := {c | cut ((q:ℝ)+1/2) < c.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf : Disjoint (frontier U) (coreClosure (h:ℤ)) := by
    apply Set.disjoint_left.mpr
    intro c hc
    have hx := frontier_lt_subset_eq continuous_const Complex.continuous_re hc
    exact upper_cut_not_mem_core hh hq hu hx.symm
  refine ⟨U,hU,hf,witness q,1,witness_mem_core hq3 hl,?_,?_,?_⟩
  · change cut ((q:ℝ)+1/2) < (q:ℝ)+1
    convert cut_lt_add_half ha using 1
    ring
  · exact GeometricInputs.unit_circle_subset_coreClosure (by exact_mod_cast hh) (by simp)
  · change ¬ cut ((q:ℝ)+1/2) < (1:ℂ).re
    simpa only [Complex.one_re] using not_lt_of_ge (le_of_lt (cut_gt_one ha))

theorem upper_vertical_family (h q : ℤ) (hq : 5 ≤ q)
    (hl : q^2+1 ≤ h) (hu : h ≤ q^2+q-3) : Classification.HasCoreSeparator h := by
  have hh : 0 ≤ h := by nlinarith [sq_nonneg q]
  have hc : (h.toNat:ℤ)=h := Int.toNat_of_nonneg hh
  have he := upper_vertical_separator (h := h.toNat) hq (hc ▸ hl) (hc ▸ hu)
  simpa only [hc] using he

end ArithmeticTopology.UpperVerticalSeparator
