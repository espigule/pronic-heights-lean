import ArithmeticTopology.RootSeries
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Order.DenselyOrdered

/-! Countability and closed-interval ingredients for the double-zero persistence
argument. The analytic scaled-perturbation implication is not assumed or claimed
in this module. -/
noncomputable section
open Set Filter Metric TopologicalSpace
open scoped Topology
namespace ArithmeticTopology.CountableObstruction

/-- Finite integer prefixes followed by a constant integer tail. -/
def tailSequence (p : Σ N : ℕ, (Fin N → ℤ) × ℤ) (n : ℕ) : ℤ :=
  if hn : n < p.1 then p.2.1 ⟨n,hn⟩ else p.2.2

/-- Eventually constant integer sequences form a countable set. -/
theorem eventually_constant_sequences_countable :
    {d : ℕ → ℤ | ∃ N a, ∀ n, N ≤ n → d n = a}.Countable := by
  apply (countable_range tailSequence).mono
  rintro d ⟨N,a,hd⟩
  refine ⟨⟨N,(fun k => d k.val),a⟩,?_⟩
  funext n
  dsimp [tailSequence]
  split_ifs with hn
  · rfl
  · exact (hd n (Nat.le_of_not_gt hn)).symm

/-- Blocking an allowed unit perturbation forces saturation at that digit. -/
theorem blocked_unit_perturbation {h a ε : ℤ}
    (ha : |a| ≤ h) (he : ε = 1 ∨ ε = -1)
    (hblocked : ¬ |a+ε| ≤ h) : a = ε*h := by
  rcases he with rfl | rfl
  · have hb := abs_le.mp ha
    by_contra hneq
    apply hblocked
    apply abs_le.mpr
    constructor <;> omega
  · have hb := abs_le.mp ha
    by_contra hneq
    apply hblocked
    apply abs_le.mpr
    constructor <;> omega

/-- Eventual blocking of a fixed sign produces an actual constant tail. -/
theorem eventually_blocked_has_constant_tail {h ε : ℤ} {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) (he : ε = 1 ∨ ε = -1)
    (hb : ∀ᶠ n in atTop, ¬ |d n+ε| ≤ h) :
    ∃ N, ∀ n, N ≤ n → d n = ε*h := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  exact ⟨N,fun n hn => blocked_unit_perturbation (hd n) he (hN n hn)⟩

/-- A nonzero analytic function has only countably many zeros in the unit disk.
This uses local isolation and second countability, not a polynomial model. -/
theorem analytic_disk_zeros_countable {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hf0 : f 0 ≠ 0) :
    {z : ℂ | ‖z‖ < 1 ∧ f z = 0}.Countable := by
  let Z : Set ℂ := {z : ℂ | ‖z‖ < 1 ∧ f z = 0}
  have ha := hf.analyticOnNhd isOpen_ball
  have hs (z : ℂ) (hz : z ∈ Z) : {z} ∈ 𝓝[Z] z := by
    have hzU : z ∈ ball (0 : ℂ) 1 := by simpa using hz.1
    have hne : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
      rcases (ha z hzU).eventually_eq_zero_or_eventually_ne_zero with he | hn
      · have hall := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected hzU he
        exact False.elim (hf0 (hall (by simp : (0 : ℂ) ∈ ball (0 : ℂ) 1)))
      · exact hn
    have hp : ∀ᶠ w in 𝓝 z, w ≠ z → f w ≠ 0 := by
      simpa using eventually_nhdsWithin_iff.mp hne
    filter_upwards [hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with w hw hwZ
    apply mem_singleton_iff.mpr
    by_contra hneq
    exact hw hneq hwZ.2
  obtain ⟨t,_htZ,htc,hcover⟩ := countable_cover_nhdsWithin hs
  apply htc.mono
  intro z hz
  obtain ⟨w,hwt,hzw⟩ := mem_iUnion₂.mp (hcover hz)
  simpa only [mem_singleton_iff.mp hzw] using hwt

/-- In particular, every bounded integer-digit series has a countable disk
zero set; its constant coefficient one rules out identically zero. -/
theorem bounded_digit_disk_zeros_countable {h : ℤ} {d : ℕ → ℤ}
    (hd : ∀ n, |d n| ≤ h) :
    {z : ℂ | ‖z‖ < 1 ∧ RootSeries.integerDigitFunction d z = 0}.Countable :=
  analytic_disk_zeros_countable (RootSeries.integerDigitFunction_differentiableOn d hd)
    (by simp [RootSeries.integerDigitFunction_zero])

/-- The union of zeros of all bounded eventually constant digit series is
countable. This supplies the arithmetic exception family in the paper. -/
theorem constant_tail_disk_zeros_countable (h : ℤ) :
    {z : ℂ | ‖z‖ < 1 ∧ ∃ d : ℕ → ℤ,
      (∀ n, |d n| ≤ h) ∧ (∃ N a, ∀ n, N ≤ n → d n = a) ∧
      RootSeries.integerDigitFunction d z = 0}.Countable := by
  let D : Set (ℕ → ℤ) := {d | (∀ n, |d n| ≤ h) ∧ ∃ N a, ∀ n, N ≤ n → d n = a}
  have hD : D.Countable := eventually_constant_sequences_countable.mono (fun _ hd => hd.2)
  have hc := hD.biUnion (fun d hd => bounded_digit_disk_zeros_countable hd.1)
  apply hc.mono
  rintro z ⟨hz,d,hd,ht,hzero⟩
  exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨⟨hd,ht⟩,⟨hz,hzero⟩⟩⟩

/-- A closed real set containing all but countably many points of a nonempty
open interval contains the closed interval, including both endpoints. -/
theorem closed_contains_interval_of_countable_exceptions {C : Set ℝ}
    (hC : IsClosed C) {a b : ℝ} (hab : a < b)
    (he : (Ioo a b \ C).Countable) : Icc a b ⊆ C := by
  have hd := he.dense_compl ℝ
  have hi : Ioo a b ⊆ closure (Ioo a b ∩ (Ioo a b \ C)ᶜ) :=
    hd.open_subset_closure_inter isOpen_Ioo
  have hs : Ioo a b ∩ (Ioo a b \ C)ᶜ ⊆ C := by
    intro x hx
    by_contra hn
    exact hx.2 ⟨hx.1,hn⟩
  have hio : Ioo a b ⊆ C := hi.trans (closure_minimal hs hC)
  rw [← closure_Ioo hab.ne]
  exact closure_minimal hio hC

end ArithmeticTopology.CountableObstruction

#print axioms ArithmeticTopology.CountableObstruction.eventually_constant_sequences_countable
#print axioms ArithmeticTopology.CountableObstruction.blocked_unit_perturbation
#print axioms ArithmeticTopology.CountableObstruction.eventually_blocked_has_constant_tail
#print axioms ArithmeticTopology.CountableObstruction.analytic_disk_zeros_countable
#print axioms ArithmeticTopology.CountableObstruction.bounded_digit_disk_zeros_countable
#print axioms ArithmeticTopology.CountableObstruction.constant_tail_disk_zeros_countable
#print axioms ArithmeticTopology.CountableObstruction.closed_contains_interval_of_countable_exceptions
