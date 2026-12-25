import ArithmeticTopology.FinitePrefixExclusion

/-! Exact rational finite-tree certificates, connected to the actual root
closure by the proved scalar-tail bound. No numerical approximation or native
oracle is used in acceptance. -/

namespace ArithmeticTopology.RationalEscapeChecker

abbrev QPoint := ℚ × ℚ

def embed (s : QPoint) : ℂ := (s.1 : ℂ) + (s.2 : ℂ) * Complex.I

def sqNorm (s : QPoint) : ℚ := s.1^2+s.2^2

def step (c s : QPoint) (d : ℤ) : QPoint :=
  (c.1*s.1-c.2*s.2-d, c.1*s.2+c.2*s.1)

/-- All digits -h,-h+1,...,h are explored. A strict rational squared-norm
inequality is the only permitted leaf acceptance rule. -/
def check (h : ℕ) (c : QPoint) (B : ℚ) : ℕ → QPoint → Bool
  | 0, s => decide (B^2 < sqNorm s)
  | N+1, s => decide (B^2 < sqNorm s) ||
      (List.range (2*h+1)).all (fun k => check h c B N (step c s ((k : ℤ)-h)))

theorem sq_norm_embed (s : QPoint) : ‖embed s‖^2 = (sqNorm s : ℝ) := by
  rw [Complex.sq_norm]
  simp [embed, sqNorm, Complex.normSq_apply, pow_two]

theorem embed_step (c s : QPoint) (d : ℤ) :
    embed (step c s d) = embed c * embed s - (d : ℂ) := by
  apply Complex.ext <;> simp [embed, step, Complex.mul_re, Complex.mul_im]

/-- The checker accepts only genuine numerical escape trees over the complete
integer alphabet; its arithmetic is interpreted exactly in the complex plane. -/
theorem check_sound {h : ℕ} {c : QPoint} {B : ℚ} (hB : 0 ≤ B)
    (N : ℕ) (s : QPoint) (ha : check h c B N s = true) :
    FinitePrefixExclusion.Escapes h (embed c) (B : ℝ) N (embed s) := by
  have leaf (t : QPoint) (ht : B^2 < sqNorm t) : (B : ℝ) < ‖embed t‖ := by
    have hsq : (B : ℝ)^2 < ‖embed t‖^2 := by
      rw [sq_norm_embed]
      exact_mod_cast ht
    have hbr : (0 : ℝ) ≤ B := by exact_mod_cast hB
    nlinarith [norm_nonneg (embed t)]
  induction N generalizing s with
  | zero => exact leaf s (of_decide_eq_true ha)
  | succ N ih =>
    rcases Bool.or_eq_true_iff.mp ha with he | he
    · exact Or.inl (leaf s (of_decide_eq_true he))
    · apply Or.inr
      intro d
      let k : ℕ := (d.val+(h : ℤ)).toNat
      have hlo := d.property.1
      have hhi := d.property.2
      have hk : k < 2*h+1 := by dsimp [k]; omega
      have hkd : (k : ℤ)-(h : ℤ)=d.val := by dsimp [k]; omega
      have ht := List.all_eq_true.mp he k (List.mem_range.mpr hk)
      have ht' := ih (step c s ((k : ℤ)-h)) ht
      rw [embed_step, hkd] at ht'
      exact ht'

/-- Exact executable acceptance implies nonmembership in the actual
unrestricted bounded-height root closure. -/
theorem check_not_mem_rootClosure {h : ℕ} (hh : 1 ≤ h) {c : QPoint} {B : ℚ}
    (hB : 0 ≤ B) (hc : 1 < ‖embed c‖)
    (hbudget : (h : ℝ)/(‖embed c‖-1) ≤ (B : ℝ)) {N : ℕ}
    (ha : check h c B N (1,0) = true) : embed c ∉ rootClosure (h : ℤ) := by
  apply FinitePrefixExclusion.escapes_not_mem_rootClosure hh hc hbudget
  simpa [embed] using check_sound hB N (1,0) ha

/-- A small exact certificate outside the height-one locus, despite lying
strictly inside the coarse nonreal Cauchy radius two. -/
theorem height_one_depth_two_check : check 1 (3/2,1) 2 2 (1,0) = true := by
  norm_num [check, step, sqNorm, List.range_succ]

theorem height_one_three_halves_add_I_not_mem :
    ((3/2 : ℂ)+Complex.I) ∉ rootClosure 1 := by
  have hs : ‖embed (3/2,1)‖^2 = (13/4 : ℝ) := by
    rw [sq_norm_embed]; norm_num [sqNorm]
  have hn : (3/2 : ℝ) < ‖embed (3/2,1)‖ := by
    nlinarith [norm_nonneg (embed (3/2,1))]
  have hc : 1 < ‖embed (3/2,1)‖ := by linarith
  have hb : (1 : ℝ)/(‖embed (3/2,1)‖-1) ≤ (2 : ℚ) := by
    apply (div_le_iff₀ (sub_pos.mpr hc)).mpr
    norm_num
    linarith
  have he := check_not_mem_rootClosure (by omega : 1 ≤ (1 : ℕ))
    (by norm_num : (0 : ℚ) ≤ 2) hc (by simpa using hb) height_one_depth_two_check
  simpa [embed] using he

end ArithmeticTopology.RationalEscapeChecker

#print axioms ArithmeticTopology.RationalEscapeChecker.check_sound
#print axioms ArithmeticTopology.RationalEscapeChecker.check_not_mem_rootClosure
#print axioms ArithmeticTopology.RationalEscapeChecker.height_one_three_halves_add_I_not_mem
