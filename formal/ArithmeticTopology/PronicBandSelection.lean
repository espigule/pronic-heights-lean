import ArithmeticTopology.PronicPhaseNormalization
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Actual least-crossing selection, including the initial shoulder band. -/
noncomputable section
namespace ArithmeticTopology.PronicBandSelection

/-- Exponential growth chooses a finite band, and minimality proves all
its phase bounds; no existence of a band is assumed. -/
theorem least_crossing {x δ : ℝ} (hx : 1<x) (hd : 0<δ)
    (hsmall : δ*x^2<1/2) :
    ∃ m : ℕ, 3≤m ∧ δ*x^(m-1)<1/2 ∧ 1/2≤δ*x^m ∧ δ*x^m<x/2 := by
  have hx0 : 0<x := by linarith
  have hex : ∃k : ℕ,1/2≤δ*x^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1/2:ℝ)/δ) hx
    refine ⟨k,?_⟩
    have he := (div_lt_iff₀ hd).mp hk
    nlinarith
  let m := Nat.find hex
  have hm : 1/2≤δ*x^m := Nat.find_spec hex
  have hm3 : 3≤m := by
    by_contra hn
    have hp : x^m≤x^2 := pow_le_pow_right₀ hx.le (by omega)
    have he := mul_le_mul_of_nonneg_left hp hd.le
    linarith
  have hprev : δ*x^(m-1)<1/2 :=
    lt_of_not_ge (Nat.find_min hex (show m-1<m by omega))
  refine ⟨m,hm3,hprev,hm,?_⟩
  have he : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
  have hp := mul_lt_mul_of_pos_right hprev hx0
  rw [he]
  nlinarith

/-- The actual terminal interval satisfies the least-crossing hypotheses. -/
theorem terminal_crossing {q x : ℝ} (hq : 4≤q)
    (hl : q-1/q^3≤x) (hr : x<q) :
    ∃m : ℕ, 3≤m ∧ (q-x)*x^(m-1)<1/2 ∧
      1/2≤(q-x)*x^m ∧ (q-x)*x^m<x/2 := by
  have hq0 : 0<q := by linarith
  have hq3 : 0<q^3 := pow_pos hq0 3
  have hq31 : 1≤q^3 := by nlinarith [sq_nonneg (q-4)]
  have hinv : 1/q^3≤1 := (div_le_one hq3).mpr hq31
  have hx : 1<x := by linarith
  have hx0 : 0<x := by linarith
  have hd : 0<q-x := by linarith
  have hdq : (q-x)*q^3≤1 := (le_div_iff₀ hq3).mp (by linarith : q-x≤1/q^3)
  have hxq : x^2<q^2 := by nlinarith
  have hmult := mul_lt_mul_of_pos_left hxq hd
  have hprod : 0≤(q-4)*((q-x)*q^2) := mul_nonneg (by linarith) (by positivity)
  have hsmall : (q-x)*x^2<1/2 := by nlinarith
  exact least_crossing hx hd hsmall

/-- The selected index gives the exact physical phase transition used by
both terminal-layer families; the initial index is three, not four. -/
theorem terminal_phases {q x : ℝ} (hq : 4≤q)
    (hl : q-1/q^3≤x) (hr : x<q) :
    ∃m : ℕ, 3≤m ∧
      0<1-2*(q-x)*x^(m-1) ∧ 1-2*(q-x)*x^(m-1)<1 ∧
      0≤2*(q-x)*x^m-1 ∧ 2*(q-x)*x^m-1<x-1 ∧
      2*(q-x)*x^m-1=x*(1-(1-2*(q-x)*x^(m-1)))-1 := by
  obtain ⟨m,hm,hprev,hcross,hupper⟩ := terminal_crossing hq hl hr
  have hq0 : 0<q := by linarith
  have hinv : 1/q^3≤1 := (div_le_one (pow_pos hq0 3)).mpr (by nlinarith [sq_nonneg (q-4)])
  have hx : 0<x := by linarith
  have hd : 0<q-x := by linarith
  have hpos : 0<(q-x)*x^(m-1) := mul_pos hd (pow_pos hx _)
  refine ⟨m,hm,by nlinarith,by nlinarith,by nlinarith,by nlinarith,?_⟩
  have he : x^m=x^(m-1)*x := by rw [←pow_succ]; congr 1; omega
  rw [he]
  ring

end ArithmeticTopology.PronicBandSelection
#print axioms ArithmeticTopology.PronicBandSelection.least_crossing
#print axioms ArithmeticTopology.PronicBandSelection.terminal_crossing
#print axioms ArithmeticTopology.PronicBandSelection.terminal_phases
