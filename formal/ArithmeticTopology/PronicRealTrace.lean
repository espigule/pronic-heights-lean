import ArithmeticTopology.PronicOrbitExclusion
import ArithmeticTopology.DoubleZeroOrbit

/-! The sharp pronic bound for the actual real core, including both signs
and the reciprocal inner region. -/
noncomputable section
namespace ArithmeticTopology.PronicRealTrace

/-- The sharp integer bound for a genuine normalized double-zero expansion. -/
theorem integer_double_zero_bound {q : ℕ} (hq : 2≤q) {x : ℝ} (hx : 1<x)
    {d : ℕ→ℤ} (hd : ∀ n, |d n|≤(q:ℤ)*((q:ℤ)-1))
    (hv : HasSum (fun n : ℕ => (d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n : ℕ => (n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0) :
    x≤q := by
  by_contra hn
  have hxq : (q:ℝ)<x := lt_of_not_ge hn
  have hcastZ : ((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  obtain ⟨s,hs,hb,ht⟩ := DoubleZeroOrbit.exists_bounded_orbit (h:=q*(q-1)) hx
    (fun n => by simpa only [hcastZ] using hd n) hv hw
  apply PronicOrbitExclusion.no_bounded_orbit (q:=(q:ℤ)) (by exact_mod_cast hq)
    (by simpa using hxq) s d hs _ ht
  intro n
  simpa only [Int.cast_natCast,Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using hb n

/-- Alternating the actual integer digits gives the same bound for either
sign of the exterior real parameter. -/
theorem integer_double_zero_abs_bound {q : ℕ} (hq : 2≤q) {x : ℝ} (hx : 1< |x|)
    {d : ℕ→ℤ} (hd : ∀ n, |d n|≤(q:ℤ)*((q:ℤ)-1))
    (hv : HasSum (fun n : ℕ => (d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n : ℕ => (n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0) :
    |x|≤q := by
  by_cases hx0 : 0≤x
  · rw [abs_of_nonneg hx0] at hx ⊢
    exact integer_double_zero_bound hq hx hd hv hw
  · have hx0' : x<0 := lt_of_not_ge hx0
    let e : ℕ→ℤ := fun n => (-1)^(n+1)*d n
    have he n : |e n|≤(q:ℤ)*((q:ℤ)-1) := by
      simpa [e,abs_mul,abs_pow] using hd n
    have hid n : (e n:ℝ)*((-x)⁻¹)^(n+1)=(d n:ℝ)*(x⁻¹)^(n+1) := by
      calc
        _ = (d n:ℝ)*(((-1:ℝ)*(-x)⁻¹)^(n+1)) := by
          simp only [e,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_pow]
          ring
        _ = _ := by simp
    have hv' : HasSum (fun n : ℕ => (e n:ℝ)*((-x)⁻¹)^(n+1)) 1 := by
      simpa only [hid] using hv
    have hw' : HasSum (fun n : ℕ => (n+1:ℝ)*(e n:ℝ)*((-x)⁻¹)^(n+1)) 0 := by
      simpa only [mul_assoc,hid] using hw
    rw [abs_of_neg hx0'] at hx ⊢
    exact integer_double_zero_bound hq hx he hv' hw'

/-- Actual real core points satisfy the pronic outer bound. No series,
continuation, or bounded-orbit premise is retained. -/
theorem real_core_abs_le {q : ℕ} (hq : 2≤q) {x : ℝ}
    (hc : (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1))) : |x|≤q := by
  by_cases hx : 1< |x|
  · have hh : 1≤q*(q-1) := by
      have hqm : 1≤q-1 := by omega
      simpa using Nat.mul_le_mul (by omega : 1≤q) hqm
    have hcastZ : ((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1) := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    obtain ⟨d,hd,hv,hw⟩ := RealAccumulation.real_core_has_value_and_weighted_sums hh hx
      (by simpa only [hcastZ] using hc)
    exact integer_double_zero_abs_bound hq hx (by simpa only [hcastZ] using hd) hv hw
  · have hqR : (2:ℝ)≤q := by exact_mod_cast hq
    linarith

/-- The complete reciprocal real-core enclosure at every pronic height. -/
theorem real_core_abs_bounds {q : ℕ} (hq : 2≤q) {x : ℝ}
    (hc : (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1))) :
    (q:ℝ)⁻¹≤|x| ∧ |x|≤q := by
  have hqR : (2:ℝ)≤q := by exact_mod_cast hq
  have hqZ : (2:ℤ)≤q := by exact_mod_cast hq
  have hqmZ : (0:ℤ)≤(q:ℤ)-1 := by omega
  have hx0 : x≠0 := by
    intro he
    subst x
    exact Classification.zero_not_mem_core (by positivity : (0:ℤ)≤(q:ℤ)*((q:ℤ)-1)) hc
  have hpos : 0< |x| := abs_pos.mpr hx0
  have hi : ((x⁻¹:ℝ):ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1)) := by
    simpa using (coreClosure_inv_iff ((q:ℤ)*((q:ℤ)-1)) (x:ℂ)).mpr hc
  have hui : |x|⁻¹≤(q:ℝ) := by simpa only [abs_inv] using real_core_abs_le hq hi
  exact ⟨(inv_le_comm₀ hpos (by linarith)).mp hui,real_core_abs_le hq hc⟩

/-- In particular, every real point strictly beyond the pronic endpoint is
excluded from the actual core. -/
theorem real_not_mem_core_of_abs_gt {q : ℕ} (hq : 2≤q) {x : ℝ}
    (hx : (q:ℝ)< |x|) : (x:ℂ)∉coreClosure ((q:ℤ)*((q:ℤ)-1)) := by
  intro hc
  exact (not_lt_of_ge (real_core_abs_le hq hc)) hx

end ArithmeticTopology.PronicRealTrace
#print axioms ArithmeticTopology.PronicRealTrace.integer_double_zero_bound
#print axioms ArithmeticTopology.PronicRealTrace.integer_double_zero_abs_bound
#print axioms ArithmeticTopology.PronicRealTrace.real_core_abs_le
#print axioms ArithmeticTopology.PronicRealTrace.real_core_abs_bounds
#print axioms ArithmeticTopology.PronicRealTrace.real_not_mem_core_of_abs_gt
