import ArithmeticTopology.Annulus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Finite digit-tree exclusion for the actual unrestricted root closure.
Each leaf is a strict numerical escape from a proved remainder bound; every
integer digit in the original height alphabet is explored at each branch. -/

noncomputable section
open Set
namespace ArithmeticTopology.FinitePrefixExclusion

abbrev Digit (h : ℕ) := MonicRootSeries.Digit (h : ℤ)
abbrev Address (h : ℕ) := ℕ → Digit h

def seriesValue {h : ℕ} (c : ℂ) (a : Address h) : ℂ :=
  ∑' n : ℕ, ((a n).val : ℂ) * (c⁻¹)^(n+1)

private theorem series_summable {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (a : Address h) :
    Summable (fun n : ℕ => ((a n).val : ℂ) * (c⁻¹)^(n+1)) :=
  MonicRootSeries.bounded_terms_summable (fun n => (a n).val)
    (fun n => MonicRootSeries.digit_abs_le (a n))
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)

/-- Every genuine digit tail obeys the sharp scalar remainder bound. -/
theorem norm_seriesValue_le {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (a : Address h) :
    ‖seriesValue c a‖ ≤ (h : ℝ) / (‖c‖ - 1) := by
  have hq : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc
  have hg := ((hasSum_geometric_of_lt_one (norm_nonneg c⁻¹) hq).mul_left
    (h : ℝ)).mul_right ‖c⁻¹‖
  have hb : ‖seriesValue c a‖ ≤ ((h : ℝ) * (1-‖c⁻¹‖)⁻¹) * ‖c⁻¹‖ := by
    apply tsum_of_norm_bounded hg
    intro n
    rw [norm_mul, norm_pow, Complex.norm_intCast]
    have hd : |((a n).val : ℝ)| ≤ (h : ℝ) := by
      exact_mod_cast MonicRootSeries.digit_abs_le (a n)
    simpa only [pow_succ, mul_assoc] using
      mul_le_mul_of_nonneg_right hd (pow_nonneg (norm_nonneg c⁻¹) (n+1))
  have hn : ‖c‖ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hc)
  have hd : ‖c‖ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hc)
  convert hb using 1
  rw [norm_inv]
  field_simp
  ring

/-- Dropping the first actual digit is exactly the inverse remainder map. -/
theorem seriesValue_tail {h : ℕ} {c : ℂ} (hc : 1 < ‖c‖) (a : Address h) :
    seriesValue c (fun n => a (n+1)) = c * seriesValue c a - ((a 0).val : ℂ) := by
  have hc0 : c ≠ 0 := by intro he; norm_num [he] at hc
  have hs := (series_summable hc a).tsum_eq_zero_add
  simp only [zero_add, pow_one] at hs
  change seriesValue c a = ((a 0).val : ℂ) * c⁻¹ +
    ∑' n : ℕ, ((a (n+1)).val : ℂ) * (c⁻¹)^(n+1+1) at hs
  have ht : (∑' n : ℕ, ((a (n+1)).val : ℂ) * (c⁻¹)^(n+1+1)) =
      seriesValue c (fun n => a (n+1)) * c⁻¹ := by
    rw [seriesValue, ← tsum_mul_right]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  rw [ht] at hs
  rw [hs]
  field_simp

/-- A finite numerical escape test, with all bounded integer digits retained.
The depth counts additional inverse steps after the current state. -/
def Escapes (h : ℕ) (c : ℂ) (B : ℝ) : ℕ → ℂ → Prop
  | 0, s => B < ‖s‖
  | N+1, s => B < ‖s‖ ∨ ∀ d : Digit h, Escapes h c B N (c*s-(d.val : ℂ))

/-- Finite escape cannot hold at the value of any actual admissible tail. -/
theorem not_escapes_seriesValue {h : ℕ} {c : ℂ} {B : ℝ}
    (hc : 1 < ‖c‖) (hB : (h : ℝ)/(‖c‖-1) ≤ B) (N : ℕ) (a : Address h) :
    ¬ Escapes h c B N (seriesValue c a) := by
  induction N generalizing a with
  | zero => exact not_lt_of_ge ((norm_seriesValue_le hc a).trans hB)
  | succ N ih =>
    rintro (hx | hx)
    · exact not_lt_of_ge ((norm_seriesValue_le hc a).trans hB) hx
    · have ht := hx (a 0)
      rw [← seriesValue_tail hc a] at ht
      exact ih (fun n => a (n+1)) ht

/-- Accepted finite-prefix arithmetic excludes the actual unrestricted root
closure, using the proved whole-plane monic reduction and series dictionary. -/
theorem escapes_not_mem_rootClosure {h : ℕ} (hh : 1 ≤ h) {c : ℂ} {B : ℝ}
    (hc : 1 < ‖c‖) (hB : (h : ℝ)/(‖c‖-1) ≤ B) {N : ℕ}
    (he : Escapes h c B N 1) : c ∉ rootClosure (h : ℤ) := by
  intro hr
  obtain ⟨d, hd, hs⟩ := (Annulus.exterior_rootClosure_iff_hasSum_digits hh hc).mp hr
  let a : Address h := fun n => ⟨d n, abs_le.mp (hd n)⟩
  have ha : seriesValue c a = 1 := hs.tsum_eq
  exact not_escapes_seriesValue hc hB N a (ha.symm ▸ he)

/-- Uniform finite-prefix arithmetic certifies an entire parameter set. -/
theorem escapes_region_disjoint {h : ℕ} (hh : 1 ≤ h) {B : ℝ} {N : ℕ}
    {S : Set ℂ} (hc : ∀ c ∈ S, 1 < ‖c‖)
    (hB : ∀ c ∈ S, (h : ℝ)/(‖c‖-1) ≤ B)
    (he : ∀ c ∈ S, Escapes h c B N 1) :
    Disjoint S (rootClosure (h : ℤ)) := by
  apply Set.disjoint_left.mpr
  intro c hs hr
  exact escapes_not_mem_rootClosure hh (hc c hs) (hB c hs) (he c hs) hr

/-- Strict finite escape is open jointly in parameter and current state.
Finiteness of the genuine digit alphabet is used at every node. -/
theorem isOpen_escapes (h : ℕ) (B : ℝ) (N : ℕ) :
    IsOpen {p : ℂ × ℂ | Escapes h p.1 B N p.2} := by
  induction N with
  | zero => exact isOpen_lt continuous_const continuous_snd.norm
  | succ N ih =>
    have hi (d : Digit h) :
        IsOpen {p : ℂ × ℂ | Escapes h p.1 B N (p.1*p.2-(d.val : ℂ))} :=
      ih.preimage (continuous_fst.prodMk
        ((continuous_fst.mul continuous_snd).sub continuous_const))
    have hf := isOpen_iInter_of_finite hi
    have ho : IsOpen {p : ℂ × ℂ | B < ‖p.2‖} :=
      isOpen_lt continuous_const continuous_snd.norm
    convert ho.union hf using 1
    ext p
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iInter, Escapes]

/-- The strict budget and a single finite tree give an open certified region. -/
def certifiedRegion (h : ℕ) (B : ℝ) (N : ℕ) : Set ℂ :=
  {c | 1 < ‖c‖ ∧ (h : ℝ) < B*(‖c‖-1) ∧ Escapes h c B N 1}

theorem certifiedRegion_isOpen (h : ℕ) (B : ℝ) (N : ℕ) :
    IsOpen (certifiedRegion h B N) := by
  exact (isOpen_lt continuous_const continuous_norm).inter
    ((isOpen_lt continuous_const
      (continuous_const.mul (continuous_norm.sub continuous_const))).inter
      ((isOpen_escapes h B N).preimage (continuous_id.prodMk continuous_const)))

theorem certifiedRegion_disjoint (h : ℕ) (hh : 1 ≤ h) (B : ℝ) (N : ℕ) :
    Disjoint (certifiedRegion h B N) (rootClosure (h : ℤ)) := by
  apply escapes_region_disjoint hh
  · intro c hc; exact hc.1
  · intro c hc
    exact (div_le_iff₀ (sub_pos.mpr hc.1)).mpr hc.2.1.le
  · intro c hc; exact hc.2.2

/-- The same explicit open region misses the actual core, including all of
its real accumulation points. -/
theorem certifiedRegion_disjoint_core (h : ℕ) (hh : 1 ≤ h) (B : ℝ) (N : ℕ) :
    Disjoint (certifiedRegion h B N) (coreClosure (h : ℤ)) := by
  exact (certifiedRegion_disjoint h hh B N).mono_right (GeometricInputs.core_subset_rootClosure _)

end ArithmeticTopology.FinitePrefixExclusion

#print axioms ArithmeticTopology.FinitePrefixExclusion.norm_seriesValue_le
#print axioms ArithmeticTopology.FinitePrefixExclusion.seriesValue_tail
#print axioms ArithmeticTopology.FinitePrefixExclusion.escapes_not_mem_rootClosure

#print axioms ArithmeticTopology.FinitePrefixExclusion.certifiedRegion_disjoint_core
#print axioms ArithmeticTopology.FinitePrefixExclusion.isOpen_escapes
