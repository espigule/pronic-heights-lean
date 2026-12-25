import ArithmeticTopology.RightShapeArcs
import ArithmeticTopology.UniformBoundedGeometry

noncomputable section
open Set
namespace ArithmeticTopology.BoundedShapeGeometry
open BarrierFamilies
open GraphSeparatorGeometry UniformBoundedGeometry BoundedUniformModel

theorem of_arcs {h : ℤ} (_hh : 1≤h) {q C : ℝ}
    (hq : 22≤q) (hC0 : 1/8≤C) (hC1 : C≤7/8)
    (hleft : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (w-C+1/16) w → z.im^2=w/q → z∉coreClosure h ∧ CertifiedDepth h.toNat 6 z)
    (htop : ∀ v ∈ Icc (3/16:ℝ) (17/16), ∀ z : ℂ,
      z.re=X q v (C+1/8) → z.im^2=(C+1/8)/q → z∉coreClosure h ∧ CertifiedDepth h.toNat 6 z)
    (hright : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (17/16) w → z.im^2=w/q → z∉coreClosure h ∧ CertifiedDepth h.toNat 6 z)
    {v : ℝ} (hv0 : -C+1/16<v) (hv1 : v<17/16)
    (hx : (X q v 0 : ℂ)∈coreClosure h) : RightShapeArcs.HasRightArcsWith h 4 (CertifiedDepth h.toNat 6) := by
  have hq0 : 0<q := by linarith
  have hqn : q≠0 := ne_of_gt hq0
  have hq2 : 2<q := by linarith
  have hC : 0<C+1/8 := by linarith
  have hheight : 0<capHeight q C := div_pos hC hq0
  have heq : q*capHeight q C=C+1/8 := by unfold capHeight; field_simp; ring
  have hwidth : leftGraph q C (capHeight q C)<rightGraph q (capHeight q C) := by
    unfold leftGraph rightGraph
    rw [heq]
    exact X_strictMono hq2 _ (by norm_num)
  have hL0:1<leftGraph q C 0:=left_at_zero_gt_one hq hC0 hC1
  have hR0:1<rightGraph q 0:=by
    unfold rightGraph
    apply X_gt_one hq <;> norm_num
  have hwb:∀T,0≤T→T≤capHeight q C→q*T∈Icc (0:ℝ) (C+1/8):=by
    intro T h0 h1
    exact ⟨mul_nonneg hq0.le h0,by nlinarith [mul_le_mul_of_nonneg_left h1 hq0.le]⟩
  refine RightShapeArcs.of_graph
    (A:=leftGraph q C) (B:=rightGraph q) (T:=capHeight q C)
    (a:=leftGraph q C 0) (b:=leftGraph q C 1-leftGraph q C 0)
    (c:=rightGraph q 0) (d:=rightGraph q 1-rightGraph q 0)
    (fun t=>by unfold leftGraph X;ring) (fun t=>by unfold rightGraph X;ring)
    hheight hwidth ?_ ?_ ?_ (by linarith) (by linarith) hx ?_ ?_
  · intro z hT hxx
    apply hleft _ (hwb _ (sq_nonneg _) hT) z hxx
    field_simp
  · intro z hT hxx
    apply hright _ (hwb _ (sq_nonneg _) hT) z hxx
    field_simp
  · intro z hT hl hr
    let L:=leftGraph q C (capHeight q C)
    let R:=rightGraph q (capHeight q C)
    have hd:0<R-L:=sub_pos.mpr hwidth
    let t:=(z.re-L)/(R-L)
    have ht:t∈Icc (0:ℝ) 1:=⟨div_nonneg (by exact sub_nonneg.mpr hl) hd.le,
      (div_le_one hd).mpr (by dsimp [R,L];linarith)⟩
    have he:z.re=(1-t)*L+t*R:=by dsimp [t];field_simp [ne_of_gt hd];ring
    apply htop (3/16+(14/16)*t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ z
    · exact he.trans (top_interpolation hqn t)
    · exact hT
  · change (0:ℝ)^2<capHeight q C ∧ leftGraph q C ((0:ℝ)^2)<X q v 0 ∧
      X q v 0<rightGraph q ((0:ℝ)^2)
    simpa [leftGraph,rightGraph] using
      And.intro hheight (And.intro (X_strictMono hq2 0 hv0) (X_strictMono hq2 0 hv1))
  · intro z hz
    have hw:=hwb _ (sq_nonneg z.im) hz.1.le
    have hleftgt:1<leftGraph q C (z.im^2):=by
      apply X_gt_one hq (by linarith [hw.1]) (by linarith [hw.2]) hw.1
    exact hleftgt.trans hz.2.1

end ArithmeticTopology.BoundedShapeGeometry
#print axioms ArithmeticTopology.BoundedShapeGeometry.of_arcs
