import ArithmeticTopology.GraphRightGeometry
import ArithmeticTopology.UniformBoundedGeometry

noncomputable section
open Set
namespace ArithmeticTopology.BoundedRightGeometry
open GraphSeparatorGeometry GraphRightGeometry UniformBoundedGeometry BoundedUniformModel

theorem right_separator_of_arcs {h : ℤ} (hh : 1≤h) {q C : ℝ}
    (hq : 22≤q) (hC0 : 1/8≤C) (hC1 : C≤7/8)
    (hleft : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (w-C+1/16) w → z.im^2=w/q → z∉coreClosure h)
    (htop : ∀ v ∈ Icc (3/16:ℝ) (17/16), ∀ z : ℂ,
      z.re=X q v (C+1/8) → z.im^2=(C+1/8)/q → z∉coreClosure h)
    (hright : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (17/16) w → z.im^2=w/q → z∉coreClosure h)
    {v : ℝ} (hv0 : -C+1/16<v) (hv1 : v<17/16)
    (hx : (X q v 0 : ℂ)∈coreClosure h) : RightCoreSeparator.HasRightSeparator h := by
  have hq0 : 0<q := by linarith
  have hqn : q≠0 := ne_of_gt hq0
  have hq2 : 2<q := by linarith
  have hC : 0<C+1/8 := by linarith
  have hcont := graphs_continuous q C
  have hheight : 0<capHeight q C := div_pos hC hq0
  have heq : q*capHeight q C=C+1/8 := by unfold capHeight; field_simp; ring
  have hwidth : leftGraph q C (capHeight q C)<rightGraph q (capHeight q C) := by
    unfold leftGraph rightGraph
    rw [heq]
    exact X_strictMono hq2 _ (by norm_num)
  refine right_separator_of_graphs hcont.1 hcont.2 hheight hwidth
    ?_ ?_ ?_ hx ?_ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure hh (by simp)) ?_ ?_
  · intro t ht z hxz hT
    have hw : (C+1/8)*t∈Icc (0:ℝ) (C+1/8) :=
      ⟨mul_nonneg hC.le ht.1,by nlinarith [ht.2]⟩
    have hqt : q*(t*capHeight q C)=(C+1/8)*t := by rw [mul_left_comm,heq]; ring
    apply hleft _ hw z
    · simpa [leftGraph,hqt] using hxz
    · rw [hT]; unfold capHeight; ring
  · intro t ht z hxz hT
    apply htop (3/16+(14/16)*t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ z
    · rw [top_interpolation hqn] at hxz
      exact hxz
    · exact hT
  · intro t ht z hxz hT
    have hw : (C+1/8)*t∈Icc (0:ℝ) (C+1/8) :=
      ⟨mul_nonneg hC.le ht.1,by nlinarith [ht.2]⟩
    have hqt : q*(t*capHeight q C)=(C+1/8)*t := by rw [mul_left_comm,heq]; ring
    apply hright _ hw z
    · simpa [rightGraph,hqt] using hxz
    · rw [hT]; unfold capHeight; ring
  · change (0:ℝ)^2<capHeight q C ∧ leftGraph q C ((0:ℝ)^2)<X q v 0 ∧
      X q v 0<rightGraph q ((0:ℝ)^2)
    simpa [leftGraph,rightGraph] using
      And.intro hheight (And.intro (X_strictMono hq2 0 hv0) (X_strictMono hq2 0 hv1))
  · intro hy
    have hy' : leftGraph q C 0<1 := by simpa [GraphSeparatorGeometry.region] using hy.2.1
    linarith [left_at_zero_gt_one hq hC0 hC1]
  · intro T hT
    have hw0 : 0≤q*T := mul_nonneg hq0.le hT.1
    have hw1 : q*T≤C+1/8 := by
      have htq := mul_le_mul_of_nonneg_left hT.2 hq0.le
      rwa [heq] at htq
    have hva : -13/16≤q*T-C+1/16 := by linarith
    have hvb : q*T-C+1/16≤17/16 := by linarith
    exact X_gt_one hq hva hvb hw0

end ArithmeticTopology.BoundedRightGeometry
#print axioms ArithmeticTopology.BoundedRightGeometry.right_separator_of_arcs
