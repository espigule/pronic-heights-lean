import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Actual phase monotonicity and exact-endpoint containment for finite bands. -/
noncomputable section
namespace ArithmeticTopology.PronicPhaseMonotonicity

/-- For every finite band used in the certificates, its phase decreases
throughout the physical terminal interval. -/
theorem strictAntiOn_phase {q : ℝ} {m : ℕ} (hq : 2≤q) (hm : 2≤m)
    (hmq : (m:ℝ)<q^2) :
    StrictAntiOn (fun x : ℝ => (q-x)*x^(m-1)) (Set.Icc (q-1/q) q) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  have he : 2+k-1=k+1 := by omega
  simp only [he]
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop)
  intro x hx
  have hxI := interior_subset hx
  have hq0 : 0<q := by linarith
  have hinv : 1/q≤1 := (div_le_one hq0).mpr (by linarith)
  have hx0 : 0<x := by linarith [hxI.1]
  have hk0 : 0≤(k:ℝ)+2 := by positivity
  have hdelta : q-x≤1/q := by linarith [hxI.1]
  have hmul := mul_le_mul_of_nonneg_left hdelta hk0
  have hquot : ((k:ℝ)+2)/q<q := (div_lt_iff₀ hq0).mpr (by push_cast at hmq; nlinarith)
  have hneg : ((k:ℝ)+1)*q-((k:ℝ)+2)*x<0 := by
    rw [mul_one_div] at hmul
    nlinarith
  have hd := ((hasDerivAt_const x q).sub (hasDerivAt_id x)).mul
    ((hasDerivAt_id x).pow (k+1))
  simp only [id_eq] at hd
  rw [hd.deriv]
  have hp : 0<x^k := pow_pos hx0 k
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_mul, sub_zero,
    zero_sub, id_eq] 
  rw [pow_succ]
  nlinarith [mul_neg_of_pos_of_neg hp hneg]

/-- Exact endpoint phase tests place a selected band inside the certificate's
rational interval; no algebraic centre is assumed or approximated. -/
theorem band_contained {q l r x : ℝ} {m : ℕ} (hq : 2≤q) (hm : 2≤m)
    (hmq : ((m+1:ℕ):ℝ)<q^2)
    (hl : l∈Set.Icc (q-1/q) q) (hr : r∈Set.Icc (q-1/q) q)
    (hx : x∈Set.Icc (q-1/q) q)
    (hlphase : 1/2<(q-l)*l^(m-1)) (hrphase : (q-r)*r^m<1/2)
    (hxleft : (q-x)*x^(m-1)≤1/2) (hxright : 1/2≤(q-x)*x^m) :
    l<x ∧ x<r := by
  have hm0 : (m:ℝ)<q^2 := by push_cast at hmq; linarith
  have hanti := strictAntiOn_phase hq hm hm0
  have hanti' := strictAntiOn_phase hq (show 2≤m+1 by omega) hmq
  constructor
  · by_contra h
    have hxl : x≤l := le_of_not_gt h
    have hle := hanti.antitoneOn hx hl hxl
    linarith
  · by_contra h
    have hrx : r≤x := le_of_not_gt h
    have hle := hanti'.antitoneOn hr hx hrx
    simp only [Nat.add_sub_cancel] at hle
    linarith

end ArithmeticTopology.PronicPhaseMonotonicity
#print axioms ArithmeticTopology.PronicPhaseMonotonicity.strictAntiOn_phase
#print axioms ArithmeticTopology.PronicPhaseMonotonicity.band_contained
