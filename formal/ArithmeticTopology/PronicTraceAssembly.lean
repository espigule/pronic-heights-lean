import ArithmeticTopology.PronicRealTrace
import ArithmeticTopology.RootSymmetry
import ArithmeticTopology.ParameterConnectedness

/-! Closing a proved exterior pronic interval under limits and the exact
root symmetries. The exterior membership premise remains explicit here;
PronicClassification supplies it from the finite and terminal covers. -/
noncomputable section
open Set
namespace ArithmeticTopology.PronicTraceAssembly

/-- Closedness supplies both endpoints of an actual exterior interval. -/
theorem closed_exterior {h : ℤ} {q : ℝ} (hq : 1<q)
    (he : ∀x : ℝ, 1<x → x<q → (x:ℂ)∈coreClosure h)
    {x : ℝ} (hl : 1≤x) (hr : x≤q) : (x:ℂ)∈coreClosure h := by
  have hc : IsClosed {y : ℝ | (y:ℂ)∈coreClosure h} :=
    isClosed_closure.preimage Complex.continuous_ofReal
  apply hc.closure_subset
  apply closure_mono (show Ioo 1 q ⊆ {y : ℝ | (y:ℂ)∈coreClosure h} from
    fun y hy => he y hy.1 hy.2)
  rw [closure_Ioo hq.ne]
  exact ⟨hl,hr⟩

/-- Inversion fills the inner interval without a second continuation proof. -/
theorem positive_interval {h : ℤ} {q : ℝ} (hq : 1<q)
    (he : ∀x : ℝ, 1<x → x<q → (x:ℂ)∈coreClosure h)
    {x : ℝ} (hl : q⁻¹≤x) (hr : x≤q) : (x:ℂ)∈coreClosure h := by
  by_cases hx : 1≤x
  · exact closed_exterior hq he hx hr
  · have hq0 : 0<q := by linarith
    have hx0 : 0<x := lt_of_lt_of_le (inv_pos.mpr hq0) hl
    have hil : 1≤x⁻¹ := (one_le_inv₀ hx0).mpr (le_of_lt (lt_of_not_ge hx))
    have hir : x⁻¹≤q := (inv_le_comm₀ hx0 hq0).mpr hl
    have hc := closed_exterior hq he hil hir
    exact (coreClosure_inv_iff h (x:ℂ)).mp (by simpa only [Complex.ofReal_inv] using hc)

/-- The sharp actual upper bound and an actual open interval give the full
reciprocal real trace, with both signs and all four endpoints. -/
theorem real_core_iff {q : ℕ} (hq : 4≤q)
    (he : ∀x : ℝ, 1<x → x<(q:ℝ) →
      (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1))) {x : ℝ} :
    (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1)) ↔
      (q:ℝ)⁻¹≤|x| ∧ |x|≤q := by
  constructor
  · exact PronicRealTrace.real_core_abs_bounds (by omega)
  · rintro ⟨hl,hr⟩
    have hqR : (4:ℝ)≤q := by exact_mod_cast hq
    have ha := positive_interval (by linarith : 1<(q:ℝ)) he hl hr
    rcases le_total 0 x with hp | hn
    · simpa only [abs_of_nonneg hp] using ha
    · have hm := RootSymmetry.core_neg_mem ha
      simpa only [abs_of_nonpos hn,Complex.ofReal_neg,neg_neg] using hm

/-- The complete actual real trace gives connectedness of the whole core. -/
theorem connected {q : ℕ} (hq : 4≤q)
    (he : ∀x : ℝ, 1<x → x<(q:ℝ) →
      (x:ℂ)∈coreClosure ((q:ℤ)*((q:ℤ)-1))) :
    IsConnected (coreClosure ((q:ℤ)*((q:ℤ)-1))) := by
  have hh : 1≤q*(q-1) := by
    have hq1 : 1≤q := by omega
    have hm1 : 1≤q-1 := by omega
    simpa using Nat.mul_le_mul hq1 hm1
  have hcast : ((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1) := by
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  rw [←hcast]
  apply ParameterConnectedness.core_connected_of_real_trace hh (a:=(q:ℝ))
    (by exact_mod_cast (show 1≤q by omega))
  intro x hx
  rw [hcast,real_core_iff hq he]
  have hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hi : (q:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ hqR
  exact and_iff_right (hi.trans hx)

end ArithmeticTopology.PronicTraceAssembly
#print axioms ArithmeticTopology.PronicTraceAssembly.closed_exterior
#print axioms ArithmeticTopology.PronicTraceAssembly.positive_interval
#print axioms ArithmeticTopology.PronicTraceAssembly.real_core_iff
#print axioms ArithmeticTopology.PronicTraceAssembly.connected
