import ArithmeticTopology.TerminalDoubleZero
import ArithmeticTopology.CompactEntryData
import ArithmeticTopology.DoubleZeroPersistence

/-! The complete closed terminal interval belongs to the actual height-six core. -/
noncomputable section
open Set
namespace ArithmeticTopology.TerminalInterval
open CentralWords TerminalRenewal TerminalWedge TerminalDoubleZero DoubleZeroPersistence

/-- Compact checked entry and the all-scale entry overlap and give genuine
integer-digit double zeros throughout the complete closed terminal interval. -/
theorem terminal_double_zeros {x : ℝ} (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    HasIntegerDoubleZero x := by
  by_cases hc : x ≤ 344373767/114791256
  · obtain ⟨ds,hd,hp,hv⟩ := CompactEntryData.compact_entry hl hc
    exact of_entry hl hr ⟨ds,hd,hp.le,hv.le⟩
  · apply terminal_interval _ hr
    have hjoin : (3-1/(5*3^15):ℝ) ≤ 344373767/114791256 := by norm_num
    exact hjoin.trans (le_of_lt (lt_of_not_ge hc))

/-- The orbit normalization agrees with the actual integer-series definition
on the entire reciprocal terminal interval. -/
theorem reciprocal_double_zeros {r : ℝ}
    (hl : (1:ℝ)/3 ≤ r) (hr : r ≤ 1000/2999) :
    r ∈ doubleZeroParameters 6 := by
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hxlow : (2999:ℝ)/1000 ≤ r⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hr0).mpr
    linarith
  have hxhigh : r⁻¹ ≤ (3:ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hr0).mpr
    linarith
  obtain ⟨d,hd,hv,hder⟩ := terminal_double_zeros hxlow hxhigh
  have he : RootSeries.integerDigitFunction d =
      Continuation.complexDigitFunction (fun n => (d n : ℝ)) := by
    funext z
    simp [RootSeries.integerDigitFunction,Continuation.complexDigitFunction]
  refine ⟨hr0,hr1,d,fun n => abs_le.mpr (hd n),?_,?_⟩
  · rw [he]
    simpa only [inv_inv] using hv
  · rw [he]
    simpa only [inv_inv] using hder

/-- The actual reciprocal active set contains both terminal endpoints. -/
theorem reciprocal_terminal_active :
    Icc ((1:ℝ)/3) (1000/2999) ⊆ activeParameters 6 := by
  have hinterval : Ioo ((1:ℝ)/3) (1000/2999) ⊆ doubleZeroParameters 6 := by
    intro r hr
    exact reciprocal_double_zeros hr.1.le hr.2.le
  have hp := double_zero_interval_subset_active (by decide : 1≤6)
    (by norm_num : (1:ℝ)/3 < 1000/2999) hinterval
  intro r hr
  apply hp
  exact ⟨hr,by constructor <;> linarith [hr.1,hr.2]⟩

/-- The full terminal trace lies in the actual core on both sides of the
unit circle. This is membership, not a claim of planar interiority. -/
theorem terminal_core_and_reciprocal {x : ℝ}
    (hl : (2999:ℝ)/1000 ≤ x) (hr : x ≤ 3) :
    (x:ℂ) ∈ coreClosure 6 ∧ ((x⁻¹:ℝ):ℂ) ∈ coreClosure 6 := by
  have hx0 : 0 < x := by linarith
  have hrl : (1:ℝ)/3 ≤ x⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ hx0).mpr
    linarith
  have hru : x⁻¹ ≤ (1000:ℝ)/2999 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hx0).mpr
    linarith
  have ha := reciprocal_terminal_active ⟨hrl,hru⟩
  have hinner := (active_iff_inner_core 6 (x⁻¹)).mp ha
  exact ⟨by simpa only [Complex.ofReal_inv,inv_inv] using ha.2.2,hinner.2.2⟩

end ArithmeticTopology.TerminalInterval
#print axioms ArithmeticTopology.TerminalInterval.terminal_double_zeros
#print axioms ArithmeticTopology.TerminalInterval.reciprocal_double_zeros
#print axioms ArithmeticTopology.TerminalInterval.reciprocal_terminal_active
#print axioms ArithmeticTopology.TerminalInterval.terminal_core_and_reciprocal
