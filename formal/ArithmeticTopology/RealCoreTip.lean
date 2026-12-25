import ArithmeticTopology.IntegerActivationPlateau
import ArithmeticTopology.WholePlaneGeometry

/-! The actual real-core maximum, including the strict square-height bound. -/
noncomputable section
open Set
namespace ArithmeticTopology.RealCoreTip

def tip (h:ℕ):ℝ:=sSup {x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)}

theorem isGreatest_tip {h:ℕ} (hh:1≤h) :
    IsGreatest {x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)} (tip h) := by
  have hc:IsClosed {x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)} := isClosed_closure.preimage Complex.continuous_ofReal
  have hn:({x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)}).Nonempty :=
    ⟨1,GeometricInputs.unit_circle_subset_coreClosure (by exact_mod_cast hh) (by norm_num)⟩
  have hb:BddAbove {x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)} :=
    ⟨1+Real.sqrt (h:ℝ),fun x hx=>(le_abs_self x).trans (ClosedUniversalTail.real_core_strict_bound hh hx).le⟩
  exact hc.isGreatest_csSup hn hb

theorem sqrt_mem_core {h:ℕ} (hh:1≤h) :
    (Complex.ofReal (Real.sqrt ((h:ℝ)+1)))∈coreClosure (h:ℤ) := by
  have hH:(1:ℝ)<(h:ℝ)+1 := by exact_mod_cast (show 1<h+1 by omega)
  have hs0:0≤Real.sqrt ((h:ℝ)+1) := Real.sqrt_nonneg _
  have hs2:(Real.sqrt ((h:ℝ)+1))^2=(h:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hs1:1<Real.sqrt ((h:ℝ)+1) := by nlinarith
  have hc:IsClosed {x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)} := isClosed_closure.preimage Complex.continuous_ofReal
  have hsub:Ioo (1:ℝ) (Real.sqrt ((h:ℝ)+1))⊆{x:ℝ | (x:ℂ)∈coreClosure (h:ℤ)} := by
    rintro x ⟨hl,hu⟩
    apply interior_subset (s:=coreClosure (h:ℤ))
    apply WholePlaneGeometry.annulus_mem_interior_core hh
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      have hi:((h:ℝ)+1)⁻¹<1 := inv_lt_one_of_one_lt₀ hH
      nlinarith
    · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      nlinarith
  have hm:Real.sqrt ((h:ℝ)+1)∈closure (Ioo (1:ℝ) (Real.sqrt ((h:ℝ)+1))) := by
    rw [closure_Ioo hs1.ne]
    exact ⟨hs1.le,le_rfl⟩
  exact closure_minimal hsub hc hm

theorem square_tip_bounds {q:ℕ} (hq:3≤q) :
    Real.sqrt ((q:ℝ)^2+1)≤tip (q^2) ∧ tip (q^2)<(q:ℝ)+1 := by
  have hh:1≤q^2 := by nlinarith
  have ht:=isGreatest_tip hh
  constructor
  · have hmem:=sqrt_mem_core hh
    have hb:=ht.2 hmem
    simpa only [Nat.cast_pow] using hb
  · have hb:=ClosedUniversalTail.real_core_strict_bound hh ht.1
    have hs:Real.sqrt ((q^2:ℕ):ℝ)=(q:ℝ) := by
      rw [Nat.cast_pow,Real.sqrt_sq_eq_abs,abs_of_nonneg (Nat.cast_nonneg q)]
    rw [hs] at hb
    linarith [le_abs_self (tip (q^2))]

theorem plateau_tip {q h:ℕ} (hq:3≤q) (hl:q^2+1≤h) (hu:h≤q*(q+1)) :
    tip h=(q:ℝ)+1 := by
  exact (IntegerActivationPlateau.greatest_real_core hq hl hu).csSup_eq

end ArithmeticTopology.RealCoreTip
#print axioms ArithmeticTopology.RealCoreTip.isGreatest_tip
#print axioms ArithmeticTopology.RealCoreTip.sqrt_mem_core
#print axioms ArithmeticTopology.RealCoreTip.square_tip_bounds
#print axioms ArithmeticTopology.RealCoreTip.plateau_tip
