import ArithmeticTopology.ClosedUniversalTail
import ArithmeticTopology.PronicRealTrace

/-! Exact integer activation thresholds and the least-double-zero plateau. -/
noncomputable section
open Set
namespace ArithmeticTopology.IntegerActivationPlateau
open DoubleZeroPersistence SquareEndpointDoubleZeros

theorem endpoint_double_zero_iff {q h:ℕ} (hq:3≤q) (hh:1≤h) :
    ((q:ℝ)+1)⁻¹∈doubleZeroParameters h ↔ q^2≤h := by
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  constructor
  · rintro ⟨hr0,hr1,d,hd,hv,hder⟩
    have hr:|((q:ℝ)+1)⁻¹|<1 := by simpa [abs_of_pos hr0] using hr1
    have hs := real_derivative_zero_secant_zero hd hr hder
    have hvw := RealAccumulation.real_zero_secant_hasSum (by positivity : (0:ℤ)≤h) hd hr hv hs
    have hb := UniversalDoubleZeroBound.integer_double_zero_bound
      (x:=(q:ℝ)+1) (by rw [abs_of_pos (by linarith)]; linarith) hd hvw.1 hvw.2
    rw [abs_of_pos (by linarith : (0:ℝ)<q+1)] at hb
    have hsq := Real.sq_sqrt (show (0:ℝ)≤h by positivity)
    have ht:(q:ℝ)^2≤h := by nlinarith [Real.sqrt_nonneg (h:ℝ)]
    exact_mod_cast ht
  · intro hqh
    obtain ⟨hr0,hr1,d,hd,hv,hder⟩ := endpoint_mem_double_zeros hq
    exact ⟨hr0,hr1,d,fun n=>(hd n).trans (by exact_mod_cast hqh),hv,hder⟩

theorem endpoint_active_iff {q h:ℕ} (hq:3≤q) (hh:1≤h) :
    ((q:ℂ)+1)∈coreClosure (h:ℤ) ↔ q^2+1≤h := by
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  have hqZ:(3:ℤ)≤q := by exact_mod_cast hq
  constructor
  · intro hc
    have hb := ClosedUniversalTail.real_core_strict_bound hh
      (x:=(q:ℝ)+1) (by simpa using hc)
    rw [abs_of_pos (by linarith : (0:ℝ)<q+1)] at hb
    have hsq := Real.sq_sqrt (show (0:ℝ)≤h by positivity)
    have ht:(q:ℝ)^2<h := by nlinarith [Real.sqrt_nonneg (h:ℝ)]
    have hn:q^2<h := by exact_mod_cast ht
    omega
  · intro hqh
    have hi:(q:ℤ)^2+1≤h := by exact_mod_cast hqh
    have he:=IntegerEndpointSeries.integer_mem_core (p:=(q:ℤ)+1) (h:=(h:ℤ))
      (by omega) (by nlinarith [sq_nonneg ((q:ℤ)-3)]) (by nlinarith)
    simpa using he

theorem least_double_zero {q h:ℕ} (hq:3≤q) (hl:q^2≤h) (hu:h≤q*(q+1)) :
    IsLeast (doubleZeroParameters h) (((q:ℝ)+1)⁻¹) := by
  have hh:1≤h := by nlinarith
  refine ⟨(endpoint_double_zero_iff hq hh).mpr hl,?_⟩
  rintro r ⟨hr0,hr1,d,hd,hv,hder⟩
  have hr:|r|<1 := by simpa [abs_of_pos hr0] using hr1
  have hs := real_derivative_zero_secant_zero hd hr hder
  have hvw := RealAccumulation.real_zero_secant_hasSum (by positivity : (0:ℤ)≤h) hd hr hv hs
  have hd' n : |d n|≤((q+1:ℕ):ℤ)*(((q+1:ℕ):ℤ)-1) :=
    (hd n).trans (by
      have hi:(h:ℤ)≤(q:ℤ)*((q:ℤ)+1) := by exact_mod_cast hu
      push_cast
      nlinarith)
  have hx:1<r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hb := PronicRealTrace.integer_double_zero_bound (q:=q+1) (by omega) hx hd'
    (by simpa only [inv_inv] using hvw.1) (by simpa only [inv_inv] using hvw.2)
  have hqp:(0:ℝ)<(q:ℝ)+1 := by positivity
  apply (inv_le_comm₀ hr0 hqp).mp
  simpa only [Nat.cast_add,Nat.cast_one] using hb

theorem greatest_real_core {q h:ℕ} (hq:3≤q) (hl:q^2+1≤h) (hu:h≤q*(q+1)) :
    IsGreatest {x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)} ((q:ℝ)+1) := by
  have hh:1≤h := by omega
  refine ⟨by simpa using (endpoint_active_iff hq hh).mpr hl,?_⟩
  intro x hx
  have hc:(x:ℂ)∈coreClosure (((q+1:ℕ):ℤ)*(((q+1:ℕ):ℤ)-1)) :=
    coreClosure_mono (by
      have hi:(h:ℤ)≤(q:ℤ)*((q:ℤ)+1) := by exact_mod_cast hu
      push_cast
      nlinarith) hx
  have hb := PronicRealTrace.real_core_abs_le (q:=q+1) (by omega) hc
  have : x≤((q+1:ℕ):ℝ) := (le_abs_self x).trans hb
  simpa only [Nat.cast_add,Nat.cast_one] using this

end ArithmeticTopology.IntegerActivationPlateau
#print axioms ArithmeticTopology.IntegerActivationPlateau.endpoint_double_zero_iff
#print axioms ArithmeticTopology.IntegerActivationPlateau.endpoint_active_iff
#print axioms ArithmeticTopology.IntegerActivationPlateau.least_double_zero
#print axioms ArithmeticTopology.IntegerActivationPlateau.greatest_real_core
