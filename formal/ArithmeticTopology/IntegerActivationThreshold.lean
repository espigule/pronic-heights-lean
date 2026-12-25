import ArithmeticTopology.IntegerActivationPlateau
import ArithmeticTopology.HeightTwoEndpointInactive

/-! Exact activity thresholds for every positive integer parameter. -/
noncomputable section
namespace ArithmeticTopology.IntegerActivationThreshold

theorem integer_mem_core_iff {p h:ℕ} (hp:3≤p) (hh:1≤h) :
    (p:ℂ)∈coreClosure (h:ℤ) ↔ (p-1)^2+1≤h := by
  have hpR:(3:ℝ)≤p := by exact_mod_cast hp
  have hpZ:(3:ℤ)≤p := by exact_mod_cast hp
  constructor
  · intro hc
    have hb:=ClosedUniversalTail.real_core_strict_bound hh (x:=(p:ℝ)) hc
    rw [abs_of_nonneg (Nat.cast_nonneg p)] at hb
    have hs:=Real.sq_sqrt (show (0:ℝ)≤h by positivity)
    have hr:((p:ℝ)-1)^2<(h:ℝ) := by nlinarith [Real.sqrt_nonneg (h:ℝ)]
    have hn:(p-1)^2<h := by
      have he:(((p-1)^2:ℕ):ℝ)=((p:ℝ)-1)^2 := by rw [Nat.cast_pow,Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      rw [←he] at hr
      exact_mod_cast hr
    omega
  · intro hph
    have hi:((p:ℤ)-1)^2+1≤(h:ℤ) := by
      have hin:(((p-1)^2+1:ℕ):ℤ)≤(h:ℤ) := by exact_mod_cast hph
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1≤p),Nat.cast_one] using hin
    exact IntegerEndpointSeries.integer_mem_core (by omega) (by nlinarith [sq_nonneg ((p:ℤ)-3)]) hi

theorem two_mem_core_iff {h:ℕ} (hh:1≤h) : (2:ℂ)∈coreClosure (h:ℤ) ↔ 3≤h := by
  constructor
  · intro hc
    by_contra hn
    have hle:(h:ℤ)≤2 := by exact_mod_cast (show h≤2 by omega)
    exact HeightTwoEndpointInactive.two_not_mem_core (coreClosure_mono hle hc)
  · intro h3
    exact IntegerEndpointSeries.integer_mem_core (p:=2) (h:=(h:ℤ)) (by norm_num)
      (by norm_num; exact_mod_cast h3) (by norm_num; exact_mod_cast (show 2≤h by omega))

end ArithmeticTopology.IntegerActivationThreshold
#print axioms ArithmeticTopology.IntegerActivationThreshold.integer_mem_core_iff
#print axioms ArithmeticTopology.IntegerActivationThreshold.two_mem_core_iff
