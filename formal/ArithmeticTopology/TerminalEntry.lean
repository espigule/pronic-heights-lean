import ArithmeticTopology.FiniteScale
import ArithmeticTopology.TerminalWedge
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Actual first-scale selection and entry at height six. -/
noncomputable section
namespace ArithmeticTopology.TerminalEntry
open CentralWords TerminalRenewal TerminalWedge

/-- The terminal displacement selects an actual first crossing scale.
The lower bound on the scale is proved from the parameter, not assumed. -/
theorem first_scale {x : ℝ} (hl : (2999 : ℝ)/1000 ≤ x) (hr : x < 3)
    (hδ : delta x ≤ 1/(5*3^15)) :
    ∃ M : ℕ, 17 ≤ M ∧ 1/5 ≤ aParam x M ∧ aParam x M < x/5 := by
  have hx : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have hex : ∃ k : ℕ, 1/5 ≤ delta x*x^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1/5 : ℝ)/delta x) hx
    refine ⟨k,?_⟩
    have hh := (div_lt_iff₀ hd).mp hk
    nlinarith
  let k := Nat.find hex
  have hk : 1/5 ≤ delta x*x^k := Nat.find_spec hex
  have hsmall : delta x*x^15 < 1/5 := by
    have hp : x^15 < (3:ℝ)^15 := pow_lt_pow_left₀ hr hx0.le (by decide)
    have hmul := mul_lt_mul_of_pos_left hp hd
    have hcap := mul_le_mul_of_nonneg_right hδ (show (0:ℝ) ≤ 3^15 by positivity)
    norm_num at hcap
    linarith
  have hk16 : 16 ≤ k := by
    by_contra hnot
    have hp : x^k ≤ x^15 := pow_le_pow_right₀ hx.le (by omega)
    have hh := mul_le_mul_of_nonneg_left hp hd.le
    linarith
  have hprev : delta x*x^(k-1) < 1/5 :=
    lt_of_not_ge (Nat.find_min hex (show k-1 < k by omega))
  refine ⟨k+1,by omega,?_,?_⟩
  · simpa [aParam] using hk
  · have hpow : x^k = x^(k-1)*x := by
      rw [← pow_succ]
      congr 1
      omega
    have hm := mul_lt_mul_of_pos_right hprev hx0
    simpa [aParam,hpow,mul_assoc,div_eq_mul_inv,mul_comm,mul_left_comm] using hm

private theorem linear_exponential_bound (k : ℕ) :
    200*(17+(k:ℝ)) < (2:ℝ)^(15+k) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 15+(k+1) = (15+k)+1 by omega,pow_succ]
    push_cast
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith

/-- The same physical scale gives the small error term used in the two
noncentral phase cases, uniformly in its unbounded integer length. -/
theorem scale_error_small {x : ℝ} {M : ℕ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x < 3) (hM : 17 ≤ M)
    (ha : aParam x M < x/5) : (M:ℝ)*delta x/(x-1) < 1/1000 := by
  have hx : 0 < x := by linarith
  have hd : 0 < delta x := by dsimp [delta]; linarith
  have hpow : x^(M-1) = x^(M-2)*x := by
    rw [← pow_succ]
    congr 1
    omega
  have hprev : delta x*x^(M-2) < 1/5 := by
    dsimp [aParam] at ha
    rw [hpow] at ha
    apply (mul_lt_mul_right hx).mp
    nlinarith
  have hp : (2:ℝ)^(M-2) ≤ x^(M-2) :=
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ x) (M-2)
  have hbound : delta x*(2:ℝ)^(M-2) < 1/5 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp hd.le) hprev
  have hg : 200*(M:ℝ) < (2:ℝ)^(M-2) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hM
    simpa [show 17+k-2=15+k by omega] using linear_exponential_bound k
  have hmul := mul_lt_mul_of_pos_right hg hd
  apply (div_lt_iff₀ (by linarith : 0 < x-1)).mpr
  nlinarith

end ArithmeticTopology.TerminalEntry
#print axioms ArithmeticTopology.TerminalEntry.first_scale
#print axioms ArithmeticTopology.TerminalEntry.scale_error_small
