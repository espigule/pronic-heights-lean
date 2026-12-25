import ArithmeticTopology.GraphSeparatorGeometry
import ArithmeticTopology.BoundedUniformModel

/-! Actual separator geometry in the exact uniform bounded chart. -/
noncomputable section
open Set
namespace ArithmeticTopology.UniformBoundedGeometry
open BoundedUniformModel

def leftGraph (q C T : ℝ) : ℝ := X q (q*T-C+1/16) (q*T)
def rightGraph (q T : ℝ) : ℝ := X q (17/16) (q*T)
def capHeight (q C : ℝ) : ℝ := (C+1/8)/q

theorem X_sub_X {q : ℝ} (hq : q≠0) (v₁ v₂ w : ℝ) :
    X q v₂ w-X q v₁ w=(q-2)/(2*q^3)*(v₂-v₁) := by
  unfold X
  field_simp
  ring

theorem X_strictMono {q : ℝ} (hq : 2<q) (w : ℝ) : StrictMono (fun v => X q v w) := by
  intro v₁ v₂ hv
  have hq0 : 0<q := by linarith
  have hp : 0<(q-2)/(2*q^3)*(v₂-v₁) :=
    mul_pos (div_pos (sub_pos.mpr hq) (by positivity)) (sub_pos.mpr hv)
  have he := X_sub_X (ne_of_gt hq0) v₁ v₂ w
  linarith

theorem graphs_continuous (q C : ℝ) :
    Continuous (leftGraph q C) ∧ Continuous (rightGraph q) := by
  unfold leftGraph rightGraph X
  constructor <;> fun_prop

theorem left_at_zero_gt_one {q C : ℝ} (hq : 22≤q)
    (hC0 : 1/8≤C) (hC1 : C≤7/8) : 1<leftGraph q C 0 := by
  have hq0 : 0<q := by linarith
  have hqn : q≠0 := ne_of_gt hq0
  have hs : 0<q^2-C-1 := by nlinarith [sq_nonneg (q-22)]
  have hp : 0<32*q*(q^2-C-1) := by positivity
  have he : (leftGraph q C 0-q)*(64*q^3)=
      32*q*(q^2-C-1)+8*q^2+22*q+5+64*C := by
    unfold leftGraph X
    field_simp
    ring
  have hd : 0<64*q^3 := by positivity
  have hepos : 0<(leftGraph q C 0-q)*(64*q^3) := by nlinarith [sq_nonneg q]
  have hg : q<leftGraph q C 0 := by nlinarith
  linarith

theorem top_interpolation {q C : ℝ} (hq : q≠0) (t : ℝ) :
    (1-t)*leftGraph q C (capHeight q C)+t*rightGraph q (capHeight q C)=
      X q (3/16+(14/16)*t) (C+1/8) := by
  unfold leftGraph rightGraph capHeight X
  field_simp
  ring

/-- A coarse physical real-part bound valid throughout all three uniform arcs. -/
theorem X_gt_one {q v w : ℝ} (hq : 22≤q) (hv0 : -13/16≤v)
    (hv1 : v≤17/16) (hw : 0≤w) : 1<X q v w := by
  have hq0 : 0<q := by linarith
  have hqn : q≠0 := ne_of_gt hq0
  have hs : 0<q^2+v+w-2 := by nlinarith [sq_nonneg (q-22)]
  have hp : 0<32*q*(q^2+v+w-2) := by positivity
  have he : (X q v w-q)*(64*q^3)=
      32*q*(q^2+v+w-2)+8*q^2+52*q+9-64*v := by
    unfold X
    field_simp
    ring
  have hd : 0<64*q^3 := by positivity
  have hepos : 0<(X q v w-q)*(64*q^3) := by nlinarith [sq_nonneg q]
  have hg : q<X q v w := by nlinarith
  linarith

/-- The original three uniform arcs, together with any actual witness in their
real gap, give an actual separator. All physical chart and frontier geometry is
discharged here; only arithmetic exclusions and actual membership are inputs. -/
theorem separator_of_arcs {h : ℤ} (hh : 1≤h) {q C : ℝ}
    (hq : 22≤q) (hC0 : 1/8≤C) (hC1 : C≤7/8)
    (hleft : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (w-C+1/16) w → z.im^2=w/q → z∉coreClosure h)
    (htop : ∀ v ∈ Icc (3/16:ℝ) (17/16), ∀ z : ℂ,
      z.re=X q v (C+1/8) → z.im^2=(C+1/8)/q → z∉coreClosure h)
    (hright : ∀ w ∈ Icc (0:ℝ) (C+1/8), ∀ z : ℂ,
      z.re=X q (17/16) w → z.im^2=w/q → z∉coreClosure h)
    {v : ℝ} (hv0 : -C+1/16<v) (hv1 : v<17/16)
    (hx : (X q v 0 : ℂ)∈coreClosure h) : Classification.HasCoreSeparator h := by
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
  refine GraphSeparatorGeometry.separator_of_graphs hcont.1 hcont.2 hheight hwidth
    ?_ ?_ ?_ hx ?_ (y:=1)
    (GeometricInputs.unit_circle_subset_coreClosure hh (by simp)) ?_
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

end ArithmeticTopology.UniformBoundedGeometry
#print axioms ArithmeticTopology.UniformBoundedGeometry.X_sub_X
#print axioms ArithmeticTopology.UniformBoundedGeometry.X_strictMono
#print axioms ArithmeticTopology.UniformBoundedGeometry.graphs_continuous
#print axioms ArithmeticTopology.UniformBoundedGeometry.left_at_zero_gt_one
#print axioms ArithmeticTopology.UniformBoundedGeometry.top_interpolation
#print axioms ArithmeticTopology.UniformBoundedGeometry.separator_of_arcs

#print axioms ArithmeticTopology.UniformBoundedGeometry.X_gt_one
