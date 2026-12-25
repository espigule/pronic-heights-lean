import ArithmeticTopology.CompactBandRenewal
import ArithmeticTopology.TerminalBounds

/-! Uniform bounds for all actual enlarged-band excursion states. -/
noncomputable section
namespace ArithmeticTopology.CompactBandBounds
open CentralWords TerminalRenewal TerminalWedge TerminalBounds

/-- A stopped positive excursion stays in one fixed rectangle, independent
of its length and of the terminal parameter. -/
theorem excursion_states_bounded {x u w : ℝ} {m : ℕ}
    (hl : (137:ℝ)/50 ≤ x)
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hc : excursionC x u w m < 2)
    (k : ℕ) (hk : k ≤ m) :
    bounded 3 (run x (centerP x+u,radiusV x+w) (List.replicate k (-2))) := by
  have hx : 0 < x := by linarith
  have hr0 : 0 < x-1 := by linarith
  have hrne := hr0.ne'
  have hck : excursionC x u w k < 2 := lt_of_le_of_lt
    (excursionC_mono (by linarith) hu hw hk) hc
  have ha0 : 0 ≤ excursionA x u k := by dsimp [excursionA]; positivity
  have hca : 2*excursionA x u k ≤ excursionC x u w k := by
    dsimp [excursionA,excursionC]
    have hnp : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have hp : 0 ≤ x^k := by positivity
    nlinarith [mul_nonneg hp (show 0 ≤ w+(k:ℝ)*u by positivity)]
  have hP0 : -2 ≤ centerP x := by
    dsimp [centerP]
    rw [le_div_iff₀ hr0]
    linarith
  have hP1 : centerP x ≤ 0 := by dsimp [centerP]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hr0.le
  have hB0 : 0 ≤ radiusV x := by dsimp [radiusV]; positivity
  have hB1 : radiusV x ≤ 1 := by
    rw [radiusV,div_le_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  rw [excursion_formula hrne]
  unfold bounded
  simp only [abs_le]
  constructor <;> constructor <;> linarith

/-- Every least excursion selected for a small terminal wedge has uniformly
bounded intermediate states, with no bound required on its word length. -/
theorem bounded_first_crossing {x u w : ℝ}
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
    (hu : 0 < u) (hw : 0 ≤ w) (hwu : w ≤ u) (huH : u < coneLevel x) :
    ∃ m : ℕ, 1 ≤ m ∧ crossingLevel x ≤ excursionC x u w m ∧
      excursionA x u m ≤ (x-2)/x^2 ∧
      excursionC x u w m < 1/x+excursionA x u m ∧
      ∀ k ≤ m, bounded 3
        (run x (centerP x+u,radiusV x+w) (List.replicate k (-2))) := by
  obtain ⟨m,hm,_,hc,ha,hcm⟩ := CompactBandRenewal.terminal_first_crossing hl hr hu hw hwu huH
  have hx : 0 < x := by linarith
  have hq : (x-2)/x^2 ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0<x^2)]
    nlinarith
  have hi : 1/x ≤ 1 := by rw [div_le_iff₀ hx]; linarith
  have hc2 : excursionC x u w m < 2 := by linarith
  exact ⟨m,hm,hc,ha,hcm,fun k hk => excursion_states_bounded hl hu.le hw hc2 k hk⟩

/-- Both available members of every terminal wedge lie in the fixed
radius-three rectangle before any compact-cone word is applied. -/
theorem paired_states_bounded {x u w : ℝ}
    (hl : (137:ℝ)/50 ≤ x) (hr : x ≤ 3)
    (hu : 0 ≤ u) (huW : u ≤ wedgeWidth x) (hw : 0 ≤ w) (hwu : w ≤ u) :
    bounded 3 (centerP x+u,radiusV x+w) ∧
      bounded 3 (centerP x+u-1,radiusV x+w-1) := by
  have hr0 : 0 < x-1 := by linarith
  have hP0 : -2 ≤ centerP x := by
    dsimp [centerP]
    rw [le_div_iff₀ hr0]
    linarith
  have hP1 : centerP x ≤ 0 := by dsimp [centerP]; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hr0.le
  have hB0 : 0 ≤ radiusV x := by dsimp [radiusV]; positivity
  have hB1 : radiusV x ≤ 1 := by
    rw [radiusV,div_le_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  have hW := (CompactBandRenewal.terminal_bounds hl hr).2.2.2.2.2.2
  unfold bounded
  simp only [abs_le]
  constructor <;> constructor <;> constructor <;> linarith

/-- The entire moving return rectangle lies in the same fixed initial
bounding rectangle used by the finite-word estimates. -/
theorem rectangle_states_bounded {x : ℝ} (hl : (137:ℝ)/50 ≤ x)
    (s : ℝ × ℝ) (hs : rectangle x s) : bounded 3 s := by
  have hr0 : 0 < x-1 := by linarith
  have hA : 3/(x-1) ≤ 3 := by rw [div_le_iff₀ hr0]; linarith
  have hB : radiusV x ≤ 3 := by
    rw [radiusV,div_le_iff₀ (by positivity : 0<(x-1)^2)]
    nlinarith
  exact ⟨hs.1.trans hA,hs.2.trans hB⟩

/-- Every prefix of a legal word of length at most five remains uniformly bounded. -/
theorem five_prefix_bound {x : ℝ} (hx : 0 ≤ x) (hx3 : x ≤ 3)
    (s : ℝ × ℝ) (hs : bounded 3 s) (ds : List ℤ) (hd : Admissible ds)
    (hn : ds.length ≤ 5) (k : ℕ) : bounded 32658 (run x s (ds.take k)) := by
  have ht : Admissible (ds.take k) := fun d hd' => hd d (List.mem_of_mem_take hd')
  have hb := word_bound hx hx3 (by norm_num : (0:ℝ)≤3) s hs (ds.take k) ht
  have hk : (ds.take k).length ≤ 5 := (List.length_take_le' k ds).trans hn
  have hcases : (ds.take k).length=0 ∨ (ds.take k).length=1 ∨
      (ds.take k).length=2 ∨ (ds.take k).length=3 ∨
      (ds.take k).length=4 ∨ (ds.take k).length=5 := by omega
  have hr : wordRadius 3 (ds.take k).length ≤ 32658 := by
    rcases hcases with h|h|h|h|h|h <;> norm_num [wordRadius,h]
  exact ⟨hb.1.trans hr,hb.2.trans hr⟩


end ArithmeticTopology.CompactBandBounds
#print axioms ArithmeticTopology.CompactBandBounds.excursion_states_bounded
#print axioms ArithmeticTopology.CompactBandBounds.bounded_first_crossing
#print axioms ArithmeticTopology.CompactBandBounds.paired_states_bounded
#print axioms ArithmeticTopology.CompactBandBounds.rectangle_states_bounded
#print axioms ArithmeticTopology.CompactBandBounds.five_prefix_bound
