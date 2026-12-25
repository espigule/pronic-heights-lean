import ArithmeticTopology.DoubleZeroLiteralBounds
import ArithmeticTopology.IntegerActivationThreshold
import ArithmeticTopology.PlateauBoundary

/-! Literal sharp pronic double-zero and boundary statements, including signed
inner parameters and the exact positive endpoint, without a connectivity premise. -/
noncomputable section
open Set
namespace ArithmeticTopology.PronicLiteralBoundary
open DoubleZeroPersistence

theorem absolute_double_zero_bound {q:ℕ} (hq:2≤q) {t:ℝ} (ht:|t|<1)
    {d:ℕ→ℤ} (hd:∀n,|d n|≤(q:ℤ)*((q:ℤ)-1))
    (hv:RootSeries.integerDigitFunction d (t:ℂ)=0)
    (hf:HasDerivAt (RootSeries.integerDigitFunction d) 0 (t:ℂ)) : (q:ℝ)⁻¹≤|t| := by
  have hqR:(2:ℝ)≤q:=by exact_mod_cast hq
  have hqZ:(2:ℤ)≤q:=by exact_mod_cast hq
  have ht0:t≠0:=by
    intro he
    subst t
    simp [RootSeries.integerDigitFunction] at hv
  have htp:0< |t|:=abs_pos.mpr ht0
  obtain ⟨hval,hweight⟩:=DoubleZeroEquations.hasSums
    (show (0:ℤ)≤(q:ℤ)*((q:ℤ)-1) from mul_nonneg (by omega) (by omega)) hd ht hv hf
  have hx:1< |t⁻¹|:=by
    rw [abs_inv]
    exact (one_lt_inv₀ htp).mpr ht
  have hb:=PronicRealTrace.integer_double_zero_abs_bound hq hx hd
    (by simpa only [inv_inv] using hval) (by simpa only [inv_inv] using hweight)
  rw [abs_inv] at hb
  exact (inv_le_comm₀ htp (by linarith : (0:ℝ)<q)).mp hb

theorem integer_endpoint {q:ℕ} (hq:3≤q) :
    (q:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1)) := by
  have hqZ:(3:ℤ)≤q:=by exact_mod_cast hq
  simpa only [Int.cast_natCast] using
    IntegerEndpointSeries.integer_mem_core (p:=(q:ℤ)) (h:=(q:ℤ)*((q:ℤ)-1))
      (by omega) (by nlinarith [sq_nonneg ((q:ℤ)-3)]) (by nlinarith)

theorem core_tail_singleton {q:ℕ} (hq:3≤q) :
    {x:ℝ | (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1)) ∧ (q:ℝ)≤x} = {(q:ℝ)} := by
  ext x
  constructor
  · rintro ⟨hc,hlo⟩
    exact le_antisymm ((le_abs_self x).trans (PronicRealTrace.real_core_abs_le (by omega) hc)) hlo
  · intro he
    have hx:x=(q:ℝ):=he
    subst x
    exact ⟨integer_endpoint hq,le_rfl⟩

theorem least_double_zero {q:ℕ} (hq:3≤q) :
    IsLeast (doubleZeroParameters (q*(q-1))) (q:ℝ)⁻¹ := by
  have hqR:(3:ℝ)≤q:=by exact_mod_cast hq
  have hqZ:(3:ℤ)≤q:=by exact_mod_cast hq
  have hc:((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1):=by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  refine ⟨⟨inv_pos.mpr (by linarith),inv_lt_one_of_one_lt₀ (by linarith),
    IntegerEndpointSeries.digits (q:ℤ),?_,?_,?_⟩,?_⟩
  · intro n
    rw [hc]
    simp only [IntegerEndpointSeries.digits]
    split_ifs
    · rw [abs_of_nonneg (by omega : 0≤2*(q:ℤ)-1)]
      nlinarith [sq_nonneg ((q:ℤ)-3)]
    · rw [abs_neg,abs_of_nonneg (sq_nonneg _)]
      nlinarith
  · simpa using (IntegerEndpointSeries.zero_and_derivative (p:=(q:ℤ)) (by omega)).1
  · simpa using (IntegerEndpointSeries.zero_and_derivative (p:=(q:ℤ)) (by omega)).2
  · exact fun _ hr=>DoubleZeroLiteralBounds.pronic_lower_bound (by omega) hr

theorem closed_tail {q:ℕ} (hq:3≤q) {x:ℝ} (hl:(q:ℝ)≤x)
    (hu:x≤(q:ℝ)*((q:ℝ)-1)+1) :
    (x:ℂ)∈frontier (rootClosure ((q:ℤ)*((q:ℤ)-1))) ∧
      ((q:ℝ)<x→(x:ℂ)∉coreClosure ((q:ℤ)*((q:ℤ)-1))) := by
  have hc:((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1):=by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  rw [←hc]
  have hh:1≤q*(q-1):=by
    have hm:1≤q-1:=by omega
    exact (Nat.mul_le_mul (by omega : 1≤q) hm)
  apply PlateauBoundary.real_boundary_of_core_bound hh
    (show (1:ℝ)<q by exact_mod_cast (show 1<q by omega))
    (fun y hy=>(le_abs_self y).trans (PronicRealTrace.real_core_abs_le (by omega) (by simpa only [hc] using hy))) hl
  simpa only [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using hu

end ArithmeticTopology.PronicLiteralBoundary
#print axioms ArithmeticTopology.PronicLiteralBoundary.absolute_double_zero_bound
#print axioms ArithmeticTopology.PronicLiteralBoundary.integer_endpoint
#print axioms ArithmeticTopology.PronicLiteralBoundary.core_tail_singleton
#print axioms ArithmeticTopology.PronicLiteralBoundary.least_double_zero
#print axioms ArithmeticTopology.PronicLiteralBoundary.closed_tail
