import ArithmeticTopology.RightCoreSeparator
import ArithmeticTopology.UniformVerticalSeparator
import ArithmeticTopology.HeightSevenSeparator

/-! The explicit vertical cuts retain their right exterior regions. -/
noncomputable section
open Set
namespace ArithmeticTopology.VerticalRightSeparators
open UniformVerticalSeparator

theorem of_line {h : ℤ} {x : ℝ} (hx : 1 < x)
    (hexclude : ∀ c : ℂ, c.re = x → c ∉ coreClosure h)
    {w : ℂ} (hw : w ∈ coreClosure h) (hwx : x < w.re) :
    RightCoreSeparator.HasRightSeparator h := by
  refine ⟨{c : ℂ | x < c.re}, isOpen_lt continuous_const Complex.continuous_re,
    ?_, fun _ hc => hx.trans hc, w, hw, hwx⟩
  apply Set.disjoint_left.mpr
  intro c hc
  have he := frontier_lt_subset_eq continuous_const Complex.continuous_re hc
  exact hexclude c he.symm

theorem lower_vertical_separator {h : ℕ} {q : ℤ} (hq : 5 ≤ q)
    (hl : q*(q-1)+1 ≤ (h:ℤ)) (hu : (h:ℤ) ≤ q^2-3) :
    RightCoreSeparator.HasRightSeparator (h:ℤ) := by
  have hq3 : 3 ≤ q := by omega
  have hqr : (3:ℝ) ≤ q := by exact_mod_cast hq3
  have hh : 1 ≤ h := by
    have : (1:ℤ) ≤ h := by nlinarith
    exact_mod_cast this
  apply of_line (cut_gt_one hqr)
  · intro c hc
    exact cut_not_mem_core hh hq3 (by exact_mod_cast hu) hc
  · exact eta_mem_core hq3 hl
  · exact cut_lt_add_half hqr

theorem vertical_family (h q : ℤ) (hq : 5 ≤ q)
    (hl : q*(q-1)+1 ≤ h) (hu : h ≤ q^2-3) :
    RightCoreSeparator.HasRightSeparator h := by
  have hh : 0 ≤ h := by nlinarith
  have hc : (h.toNat:ℤ)=h := Int.toNat_of_nonneg hh
  have he := lower_vertical_separator (h := h.toNat) hq (hc ▸ hl) (hc ▸ hu)
  simpa only [hc] using he

theorem height_seven : RightCoreSeparator.HasRightSeparator 7 := by
  apply of_line (x:=16/5) (by norm_num)
    (fun _ hc => HeightSevenSeparator.line_not_mem_core hc)
    (eta_mem_core (h:=7) (q:=3) (by norm_num) (by norm_num))
  norm_num [eta]

theorem height_thirteen : RightCoreSeparator.HasRightSeparator 13 := by
  apply of_line (cut_gt_one (by norm_num : (3:ℝ)≤4))
  · intro c hc
    exact cut_not_mem_core (by decide : 1≤13) (q:=4) (by norm_num) (by norm_num) hc
  · exact eta_mem_core (h:=13) (q:=4) (by norm_num) (by norm_num)
  · exact cut_lt_add_half (by norm_num : (3:ℝ)≤4)

end ArithmeticTopology.VerticalRightSeparators
#print axioms ArithmeticTopology.VerticalRightSeparators.of_line
#print axioms ArithmeticTopology.VerticalRightSeparators.lower_vertical_separator
#print axioms ArithmeticTopology.VerticalRightSeparators.vertical_family
#print axioms ArithmeticTopology.VerticalRightSeparators.height_seven
#print axioms ArithmeticTopology.VerticalRightSeparators.height_thirteen
