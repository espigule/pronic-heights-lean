import ArithmeticTopology.RightAlgebraicArcs
import ArithmeticTopology.UniformVerticalSeparator
import ArithmeticTopology.HeightSevenSeparator

/-! The explicit vertical cuts retain their right exterior regions. -/
noncomputable section
open Set
namespace ArithmeticTopology.VerticalAlgebraicSeparators
open UniformVerticalSeparator

theorem of_line {h : ℤ} {x : ℝ} (hx : 1 < x)
    (hexclude : ∀ c : ℂ, c.re = x → c ∉ coreClosure h)
    {w : ℂ} (hw : w ∈ coreClosure h) (hwx : x < w.re) :
    RightAlgebraicArcs.HasRightArcs h 1 := by
  let arc:=AlgebraicArcs.parabola x 0 univ
  refine ⟨[arc],by simp,?_,?_,?_,{c:ℂ|x<c.re},isOpen_lt continuous_const Complex.continuous_re,
    (fun _ hc=>hx.trans hc),⟨w,hw,hwx⟩,?_⟩
  · intro a ha
    have he:a=arc:=List.mem_singleton.mp ha
    subst a
    exact AlgebraicArcs.parabola_quadratic _ _ convex_univ
  · intro a ha z hz
    have he:a=arc:=List.mem_singleton.mp ha
    subst a
    obtain ⟨t,_,rfl⟩:=hz
    apply hexclude
    simp [arc,AlgebraicArcs.parabola]
  · intro a ha hz
    have he:a=arc:=List.mem_singleton.mp ha
    subst a
    obtain ⟨t,_,he⟩:=hz
    have H:=congrArg Complex.re he
    simp [arc,AlgebraicArcs.parabola] at H
    linarith
  · intro z hz
    have he:=frontier_lt_subset_eq continuous_const Complex.continuous_re hz
    refine ⟨arc,by simp,z.im,mem_univ _,?_⟩
    apply Complex.ext
    · simpa [arc,AlgebraicArcs.parabola] using he
    · rfl

theorem lower_vertical_separator {h : ℕ} {q : ℤ} (hq : 5 ≤ q)
    (hl : q*(q-1)+1 ≤ (h:ℤ)) (hu : (h:ℤ) ≤ q^2-3) :
    RightAlgebraicArcs.HasRightArcs (h:ℤ) 1 := by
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
    RightAlgebraicArcs.HasRightArcs h 1 := by
  have hh : 0 ≤ h := by nlinarith
  have hc : (h.toNat:ℤ)=h := Int.toNat_of_nonneg hh
  have he := lower_vertical_separator (h := h.toNat) hq (hc ▸ hl) (hc ▸ hu)
  simpa only [hc] using he

theorem height_seven : RightAlgebraicArcs.HasRightArcs 7 1 := by
  apply of_line (x:=16/5) (by norm_num)
    (fun _ hc => HeightSevenSeparator.line_not_mem_core hc)
    (eta_mem_core (h:=7) (q:=3) (by norm_num) (by norm_num))
  norm_num [eta]

theorem height_thirteen : RightAlgebraicArcs.HasRightArcs 13 1 := by
  apply of_line (cut_gt_one (by norm_num : (3:ℝ)≤4))
  · intro c hc
    exact cut_not_mem_core (by decide : 1≤13) (q:=4) (by norm_num) (by norm_num) hc
  · exact eta_mem_core (h:=13) (q:=4) (by norm_num) (by norm_num)
  · exact cut_lt_add_half (by norm_num : (3:ℝ)≤4)

end ArithmeticTopology.VerticalAlgebraicSeparators
#print axioms ArithmeticTopology.VerticalAlgebraicSeparators.of_line
#print axioms ArithmeticTopology.VerticalAlgebraicSeparators.lower_vertical_separator
#print axioms ArithmeticTopology.VerticalAlgebraicSeparators.vertical_family
#print axioms ArithmeticTopology.VerticalAlgebraicSeparators.height_seven
#print axioms ArithmeticTopology.VerticalAlgebraicSeparators.height_thirteen
