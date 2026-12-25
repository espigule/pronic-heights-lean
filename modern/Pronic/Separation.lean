import Pronic.PairZeros

/-!
# Separation of coefficient blocks near a real double zero

The comparison argument of Section 4 of the paper. A *reference* is an integer series
`a = 1 + a₁ z + ∑_{j ≥ 2} a_j z^j` with `m ≤ a_j ≤ h` for `j ≥ 2` and a real double zero `t`, at which
three inequalities hold (`Ref`). There is a radius `ρ` (`Ref.exists_radius`) such that the following
holds for every series `G` with the same digit bounds and a real zero within `ρ` of `t`
(`Radius.separation`): the negative departures from `G` with degrees in `[N, j)` share no qualifying
zero within `ρ` of `t` with any other admissible series, provided the digits `G_N` and `G_j` exceed
`m`. The series `G` need not have a double zero.
-/

-- The same source compiles with Lean 4.19 and Lean 4.37.1. A few closing steps are needed by only one
-- of the two versions of Mathlib; the linters would report them in the other one.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open Filter Topology Set
open scoped ComplexConjugate

namespace Pronic.Cascade

noncomputable section

/-! ### Real points -/

/-- `f(t)` for real `t`. -/
def rval (c : ℕ → ℤ) (t : ℝ) : ℝ := ∑' n, (c n : ℝ) * t ^ n

/-- `t f'(t)` for real `t`. -/
def rder (c : ℕ → ℤ) (t : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ) * (c n : ℝ) * t ^ n

theorem val_ofReal (c : ℕ → ℤ) (t : ℝ) : val c t = (rval c t : ℂ) := by
  unfold val rval
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => by push_cast; ring

theorem ofReal_mul_dval (c : ℕ → ℤ) (t : ℝ) : (t : ℂ) * dval c t = (rder c t : ℂ) := by
  unfold dval rder
  rw [Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have := ofReal_mul_dd t n
  push_cast
  linear_combination (c n : ℂ) * this

theorem Q_ofReal {c : ℕ → ℤ} {t : ℝ} (ht : t ≠ 0) : Q c t ↔ rval c t = 0 ∧ rder c t = 0 := by
  have h1 := val_ofReal c t
  have h2 := ofReal_mul_dval c t
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  constructor
  · rintro ⟨h3, h4⟩
    rw [h3] at h1
    rw [h4, mul_zero] at h2
    exact ⟨by exact_mod_cast h1.symm, by exact_mod_cast h2.symm⟩
  · rintro ⟨h3, h4⟩
    refine ⟨by rw [h1, h3, Complex.ofReal_zero], ?_⟩
    rw [h4, Complex.ofReal_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left ht'

theorem abs_coeff_le {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) (n : ℕ) : |(c n : ℝ)| ≤ B := by
  exact_mod_cast hc n

theorem summable_rval {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Summable fun n => (c n : ℝ) * t ^ n := by
  refine Summable.of_norm_bounded (g := _) (summable_u0 B h0 h1) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg h0.le n)]
  exact mul_le_mul_of_nonneg_right (abs_coeff_le hc n) (pow_nonneg h0.le n)

theorem summable_rder {B : ℤ} {c : ℕ → ℤ} (hc : Bdd B c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    Summable fun n : ℕ => (n : ℝ) * (c n : ℝ) * t ^ n := by
  have h := (summable_u1 (B * t) h0 h1)
  refine Summable.of_norm_bounded (g := _) h fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h0.le n), Nat.abs_cast]
  have h2 := mul_le_mul_of_nonneg_left (abs_coeff_le hc n)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pow_nonneg h0.le n))
  have e : (B : ℝ) * t * (n * t ^ n / t) = n * t ^ n * B := by field_simp <;> ring
  rw [e]
  linarith

theorem hasSum_succ_geom {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    HasSum (fun j : ℕ => ((j : ℝ) + 1) * t ^ j) (1 / (1 - t) ^ 2) := by
  have h2 := hasSum_coe_mul_geometric_of_norm_lt_one (r := t) (by rwa [Real.norm_of_nonneg h0.le])
  have h3 := hasSum_geometric_of_lt_one h0.le h1
  have h4 : 1 - t ≠ 0 := by linarith
  convert h2.add h3 using 1
  · ext j; ring
  · field_simp
    ring

/-- First inequality: a tail that starts with a negative coefficient. -/
theorem neg_ineq {B l : ℤ} {E : ℕ → ℤ} (hE : Bdd B E) (h0 : E 0 ≤ -1) (h1 : E 1 ≤ l) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hI : 0 < 2 - l * t - B * t ^ 3 / (1 - t) ^ 2) :
    2 * rval E t < rder E t := by
  have s1 := summable_rval hE ht0 ht1
  have s2 := summable_rder hE ht0 ht1
  have s : Summable fun n : ℕ => (n : ℝ) * (E n : ℝ) * t ^ n - 2 * ((E n : ℝ) * t ^ n) :=
    s2.sub (s1.mul_left 2)
  have e : rder E t - 2 * rval E t = ∑' n : ℕ, ((n : ℝ) * (E n : ℝ) * t ^ n - 2 * ((E n : ℝ) * t ^ n)) := by
    unfold rder rval
    rw [s2.tsum_sub (s1.mul_left 2), tsum_mul_left]
  have h2 := s.sum_add_tsum_nat_add 3
  have h3 := (hasSum_succ_geom ht0 ht1).mul_left (-(B : ℝ) * t ^ 3)
  have h4 : -(B : ℝ) * t ^ 3 * (1 / (1 - t) ^ 2) ≤
      ∑' i, (((i + 3 : ℕ) : ℝ) * (E (i + 3) : ℝ) * t ^ (i + 3) - 2 * ((E (i + 3) : ℝ) * t ^ (i + 3))) := by
    refine hasSum_le (fun i => ?_) h3 ((summable_nat_add_iff 3).2 s).hasSum
    have h5 := (abs_le.1 (abs_coeff_le hE (i + 3))).1
    have h6 : 0 ≤ ((i : ℝ) + 1) * t ^ (i + 3) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    push_cast
    calc -(B : ℝ) * t ^ 3 * (((i : ℝ) + 1) * t ^ i) = ((i : ℝ) + 1) * t ^ (i + 3) * -(B : ℝ) := by ring
      _ ≤ ((i : ℝ) + 1) * t ^ (i + 3) * (E (i + 3) : ℝ) := h7
      _ = _ := by ring
  have h8 : (E 0 : ℝ) ≤ -1 := by exact_mod_cast h0
  have h9 : (E 1 : ℝ) ≤ l := by exact_mod_cast h1
  have h10 : (E 1 : ℝ) * t ≤ l * t := by gcongr
  have h11 : -(B : ℝ) * t ^ 3 * (1 / (1 - t) ^ 2) = -(B * t ^ 3 / (1 - t) ^ 2) := by ring
  rw [h11] at h4
  rw [← e] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  push_cast at h2 h4
  norm_num at h2
  linarith

/-- Second inequality: a tail that starts with a positive coefficient. -/
theorem pos_ineq {B l : ℤ} {C : ℕ → ℤ} (hC : Bdd B C) (h0 : 1 ≤ C 0) (h1 : ∀ i, 2 ≤ i → C i ≤ l)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hI : l * t ^ 2 / (1 - t) ^ 2 < 1) :
    rder C t < rval C t := by
  have s1 := summable_rval hC ht0 ht1
  have s2 := summable_rder hC ht0 ht1
  have s : Summable fun n : ℕ => (C n : ℝ) * t ^ n - (n : ℝ) * (C n : ℝ) * t ^ n := s1.sub s2
  have e : rval C t - rder C t = ∑' n : ℕ, ((C n : ℝ) * t ^ n - (n : ℝ) * (C n : ℝ) * t ^ n) := by
    unfold rder rval
    rw [s1.tsum_sub s2]
  have h2 := s.sum_add_tsum_nat_add 2
  have h3 := (hasSum_succ_geom ht0 ht1).mul_left (-(l : ℝ) * t ^ 2)
  have h4 : -(l : ℝ) * t ^ 2 * (1 / (1 - t) ^ 2) ≤
      ∑' i, ((C (i + 2) : ℝ) * t ^ (i + 2) - ((i + 2 : ℕ) : ℝ) * (C (i + 2) : ℝ) * t ^ (i + 2)) := by
    refine hasSum_le (fun i => ?_) h3 ((summable_nat_add_iff 2).2 s).hasSum
    have h5 : (C (i + 2) : ℝ) ≤ l := by exact_mod_cast h1 (i + 2) (by omega)
    have h6 : 0 ≤ ((i : ℝ) + 1) * t ^ (i + 2) := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    push_cast
    calc -(l : ℝ) * t ^ 2 * (((i : ℝ) + 1) * t ^ i) = -(((i : ℝ) + 1) * t ^ (i + 2) * l) := by ring
      _ ≤ -(((i : ℝ) + 1) * t ^ (i + 2) * (C (i + 2) : ℝ)) := by linarith
      _ = _ := by ring
  have h8 : (1 : ℝ) ≤ C 0 := by exact_mod_cast h0
  have h11 : -(l : ℝ) * t ^ 2 * (1 / (1 - t) ^ 2) = -(l * t ^ 2 / (1 - t) ^ 2) := by ring
  rw [h11] at h4
  rw [← e] at h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  push_cast at h2 h4
  norm_num at h2
  linarith

/-- Third inequality: a tail that starts with a coefficient at most `-2` is negative. -/
theorem two_ineq {B l : ℤ} {D : ℕ → ℤ} (hD : Bdd B D) (h0 : D 0 ≤ -2) (h1 : ∀ i, 1 ≤ i → D i ≤ l)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hI : l * t / (1 - t) < 2) : rval D t < 0 := by
  have s := summable_rval hD ht0 ht1
  have h2 := s.sum_add_tsum_nat_add 1
  have h3 := (hasSum_geometric_of_lt_one ht0.le ht1).mul_left ((l : ℝ) * t)
  have h4 : ∑' i, (D (i + 1) : ℝ) * t ^ (i + 1) ≤ l * t * (1 - t)⁻¹ := by
    refine hasSum_le (fun i => ?_) ((summable_nat_add_iff 1).2 s).hasSum h3
    have h5 : (D (i + 1) : ℝ) ≤ l := by exact_mod_cast h1 (i + 1) (by omega)
    calc (D (i + 1) : ℝ) * t ^ (i + 1) ≤ l * t ^ (i + 1) := by gcongr
      _ = l * t * t ^ i := by ring
  have h8 : (D 0 : ℝ) ≤ -2 := by exact_mod_cast h0
  have e : rval D t = ∑' n, (D n : ℝ) * t ^ n := rfl
  rw [← e] at h2
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h2
  rw [div_eq_mul_inv] at hI
  linarith

theorem rval_shift {B : ℤ} {D : ℕ → ℤ} (hD : Bdd B D) {k : ℕ} (h : ∀ i < k, D i = 0) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) : rval D t = t ^ k * rval (fun i => D (i + k)) t := by
  unfold rval
  rw [← (summable_rval hD ht0 ht1).sum_add_tsum_nat_add k, Finset.sum_eq_zero, zero_add,
    ← tsum_mul_left]
  · exact tsum_congr fun i => by ring
  · intro i hi
    rw [h i (Finset.mem_range.1 hi)]
    simp

theorem rder_shift {B : ℤ} {D : ℕ → ℤ} (hD : Bdd B D) {k : ℕ} (h : ∀ i < k, D i = 0) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    rder D t = t ^ k * (rder (fun i => D (i + k)) t + k * rval (fun i => D (i + k)) t) := by
  have hb : Bdd B fun i => D (i + k) := fun i => hD _
  unfold rval rder
  rw [← (summable_rder hD ht0 ht1).sum_add_tsum_nat_add k, Finset.sum_eq_zero, zero_add,
    ← tsum_mul_left, ← (summable_rder hb ht0 ht1).tsum_add ((summable_rval hb ht0 ht1).mul_left _),
    ← tsum_mul_left]
  · exact tsum_congr fun i => by push_cast; ring
  · intro i hi
    rw [h i (Finset.mem_range.1 hi)]
    simp

theorem rval_sub_shift {B : ℤ} {c c' : ℕ → ℤ} (hc : Bdd B c) (hc' : Bdd B c') {k : ℕ}
    (h : ∀ i < k, c i = c' i) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    rval c t - rval c' t = t ^ k * rval (fun i => c (i + k) - c' (i + k)) t := by
  have := val_sub_shift hc hc' h (z := (t : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg ht0.le])
  rw [val_ofReal, val_ofReal, val_ofReal] at this
  exact_mod_cast this

/-- The first nonzero coefficient, if there is one, is negative. -/
def NegLead (D : ℕ → ℤ) : Prop := ∀ i, (∀ j < i, D j = 0) → D i ≤ 0

theorem NegLead.le {B l : ℤ} {D : ℕ → ℤ} (hD : Bdd B D) (hl : ∀ i, D i ≤ l) (hn : NegLead D) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hI : 0 < 2 - l * t - B * t ^ 3 / (1 - t) ^ 2)
    (hv : 0 ≤ rval D t) : rval D t ≤ rder D t := by
  classical
  by_cases h0 : ∀ i, D i = 0
  · simp [rval, rder, h0]
  · simp only [not_forall] at h0
    set s := Nat.find h0 with hs
    have h1 : D s ≠ 0 := Nat.find_spec h0
    have h2 : ∀ i < s, D i = 0 := fun i hi => by
      by_contra hcon
      exact Nat.find_min h0 hi hcon
    have h3 : D s ≤ -1 := by
      have := hn s h2
      omega
    have hb : Bdd B fun i => D (i + s) := fun i => hD _
    have h4 := neg_ineq (E := fun i => D (i + s)) hb (by simpa using h3) (hl _) ht0 ht1 hI
    rw [rval_shift hD h2 ht0 ht1] at hv ⊢
    rw [rder_shift hD h2 ht0 ht1]
    have hp : 0 < t ^ s := by positivity
    have h5 : 0 ≤ rval (fun i => D (i + s)) t := (mul_nonneg_iff_of_pos_left hp).1 hv
    have h6 : 0 ≤ (s : ℝ) * rval (fun i => D (i + s)) t := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hp.le

/-! ### References -/

/-- A reference series with a real double zero `t` at which the comparison inequalities hold. -/
structure Ref (h m : ℤ) (a : ℕ → ℤ) (t : ℝ) : Prop where
  m1 : 1 ≤ m
  mh : m ≤ h
  a0 : a 0 = 1
  a1 : |a 1| ≤ h
  dig : ∀ j, 2 ≤ j → m ≤ a j ∧ a j ≤ h
  t0 : 0 < t
  t1 : t < 1
  zero : rval a t = 0
  der : rder a t = 0
  I1 : ((h - m : ℤ) : ℝ) * t / (1 - t) < 2
  I2 : ((h - m : ℤ) : ℝ) * t ^ 2 / (1 - t) ^ 2 < 1
  I3 : 0 < 2 - ((h - m : ℤ) : ℝ) * t - ((2 * h : ℤ) : ℝ) * t ^ 3 / (1 - t) ^ 2

variable {h m : ℤ} {a : ℕ → ℤ} {t : ℝ}

theorem Ref.bdd (R : Ref h m a t) : Bdd h a := fun n => by
  have h1 := R.m1
  have h2 := R.mh
  match n with
  | 0 => rw [R.a0]; simp; omega
  | 1 => exact R.a1
  | n + 2 =>
    obtain ⟨h3, h4⟩ := R.dig (n + 2) (by omega)
    rw [abs_le]; omega

theorem Ref.norm_t (R : Ref h m a t) : ‖(t : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg R.t0.le]
  exact R.t1

theorem Ref.qual (R : Ref h m a t) : Q a t := (Q_ofReal R.t0.ne').2 ⟨R.zero, R.der⟩

/-- No tail that starts with a negative coefficient has a double zero at `t`. -/
theorem Ref.not_Q_neg (R : Ref h m a t) {E : ℕ → ℤ} (hE : Bdd (2 * h) E) (h0 : E 0 ≤ -1)
    (h1 : E 1 ≤ h - m) : ¬ Q E t := fun hQ => by
  obtain ⟨h2, h3⟩ := (Q_ofReal R.t0.ne').1 hQ
  have := neg_ineq hE h0 h1 R.t0 R.t1 R.I3
  rw [h2, h3] at this
  linarith

/-- **Rigidity**: the reference is the only admissible series with a double zero at `t`. -/
theorem Ref.unique (R : Ref h m a t) {c : ℕ → ℤ} (hc : Bdd h c) (hc0 : 1 ≤ c 0)
    (hQ : Q c t) : c = a := by
  classical
  by_contra hne
  have hex : ∃ i, c i ≠ a i := by
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    exact hne (funext hcon)
  set k := Nat.find hex with hk
  have h1 : c k ≠ a k := Nat.find_spec hex
  have h2 : ∀ i < k, c i = a i := fun i hi => by
    by_contra hcon
    exact Nat.find_min hex hi hcon
  have hb := hc.sub_shift R.bdd k
  have h3 := hQ.sub_shift hc R.bdd h2 R.norm_t (by exact_mod_cast R.t0.ne') R.qual
  rcases lt_or_gt_of_ne h1 with h4 | h4
  · have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h5 | h5
      · rw [h5, R.a0] at h4; omega
      · exact h5
    refine R.not_Q_neg hb ?_ ?_ h3
    · show c (0 + k) - a (0 + k) ≤ -1
      rw [zero_add]; omega
    · have h5 := (R.dig (1 + k) (by omega)).1
      have h6 := (abs_le.1 (hc (1 + k))).2
      show c (1 + k) - a (1 + k) ≤ h - m
      omega
  · obtain ⟨h5, h6⟩ := (Q_ofReal R.t0.ne').1 h3
    have := pos_ineq (l := h - m) hb (by show 1 ≤ c (0 + k) - a (0 + k); rw [zero_add]; omega) (fun i hi => by
      have h5 := (R.dig (i + k) (by omega)).1
      have h6 := (abs_le.1 (hc (i + k))).2
      show c (i + k) - a (i + k) ≤ h - m
      omega) R.t0 R.t1 R.I2
    rw [h5, h6] at this
    linarith

/-- The second divided difference of the reference at its double zero is positive. -/
theorem Ref.sval_pos (R : Ref h m a t) : 0 < (sval a t t).re := by
  have hs : Summable fun n : ℕ => (a n : ℝ) * (n * (n - 1) * t ^ n) := by
    have h1 := summable_u2 ((h : ℝ) * t ^ 2) R.t0 R.t1
    refine Summable.of_norm_bounded (g := _) h1 fun n => ?_
    have h2 : (0 : ℝ) ≤ n * (n - 1) := by
      rcases Nat.eq_zero_or_pos n with h3 | h3
      · simp [h3]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h3
        exact mul_nonneg (by positivity) (by linarith)
    have h4 : (0 : ℝ) ≤ n * (n - 1) * t ^ n := mul_nonneg h2 (pow_nonneg R.t0.le n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h4]
    have ht := R.t0.ne'
    have e : (h : ℝ) * t ^ 2 * (n ^ 2 * t ^ n / t ^ 2) = h * (n ^ 2 * t ^ n) := by field_simp <;> ring
    rw [e]
    have hh : (0 : ℝ) ≤ h := le_trans (abs_nonneg _) (abs_coeff_le R.bdd 0)
    refine mul_le_mul (abs_coeff_le R.bdd n) ?_ h4 hh
    have : (n : ℝ) * (n - 1) ≤ n ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_le_mul_of_nonneg_right this (pow_nonneg R.t0.le n)
  have e : 2 * (t : ℂ) ^ 2 * sval a t t = ((∑' n : ℕ, (a n : ℝ) * (n * (n - 1) * t ^ n) : ℝ) : ℂ) := by
    unfold sval
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have := ofReal_mul_sd t n
    push_cast
    linear_combination (a n : ℂ) * this
  have hpos : 0 < ∑' n : ℕ, (a n : ℝ) * (n * (n - 1) * t ^ n) := by
    refine hs.tsum_pos (fun n => ?_) 2 ?_
    · match n with
      | 0 => simp
      | 1 => simp
      | n + 2 =>
        have h1 : (0 : ℝ) ≤ a (n + 2) := by
          have := (R.dig (n + 2) (by omega)).1
          have h2 := R.m1
          exact_mod_cast (by omega : (0 : ℤ) ≤ a (n + 2))
        have h3 : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * t ^ (n + 2) := by
          refine mul_nonneg (mul_nonneg (by positivity) ?_) (pow_nonneg R.t0.le _)
          push_cast
          linarith [Nat.cast_nonneg (α := ℝ) n]
        exact mul_nonneg h1 h3
    · have h1 : (0 : ℝ) < a 2 := by
        have := (R.dig 2 le_rfl).1
        have h2 := R.m1
        exact_mod_cast (by omega : (0 : ℤ) < a 2)
      have := R.t0
      norm_num
      positivity
  have h2 := congrArg Complex.re e
  have e3 : 2 * (t : ℂ) ^ 2 * sval a t t = ((2 * t ^ 2 : ℝ) : ℂ) * sval a t t := by push_cast; ring
  rw [e3, Complex.re_ofReal_mul, Complex.ofReal_re] at h2
  rw [← h2] at hpos
  have ht := R.t0
  exact (pos_iff_pos_of_mul_pos hpos).1 (by positivity)

end

end Pronic.Cascade
