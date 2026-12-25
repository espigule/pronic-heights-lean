import ArithmeticTopology.RightShapeArcs
import ArithmeticTopology.UniformVerticalSeparator
import ArithmeticTopology.HeightSevenSeparator

/-! The explicit vertical cuts retain their right exterior regions. -/
noncomputable section
open Set
namespace ArithmeticTopology.VerticalShapeArcs
open UniformVerticalSeparator

theorem of_line {extra:ℂ→Prop} {h : ℤ} {x : ℝ} (hx : 1 < x)
    (hexclude : ∀ c : ℂ, c.re = x → c ∉ coreClosure h ∧ extra c)
    {w : ℂ} (hw : w ∈ coreClosure h) (hwx : x < w.re) :
    RightShapeArcs.HasRightArcsWith h 1 extra := by
  let arc:=AlgebraicArcs.parabola x 0 univ
  refine ⟨[arc],by simp,?_,?_,?_,{c:ℂ|x<c.re},isOpen_lt continuous_const Complex.continuous_re,
    (fun _ hc=>hx.trans hc),⟨w,hw,hwx⟩,?_⟩
  · intro a ha
    have he:a=arc:=List.mem_singleton.mp ha
    subst a
    exact ⟨AlgebraicArcs.parabola_quadratic _ _ convex_univ,StraightParabolicArcs.parabola_shape _ _ _⟩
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

open BarrierFamilies

theorem cut_depth {h:ℕ} {q:ℤ} (hq:3≤q) (hu:(h:ℝ)≤(q:ℝ)^2-3)
    {z:ℂ} (hz:z.re=cut q) : CertifiedDepth h 1 z := by
  have hqr:(3:ℝ)≤q:=by exact_mod_cast hq
  obtain ⟨hA,hB⟩:=cut_margins hqr hu
  have hk:((2*q-1:ℤ):ℝ)=2*(q:ℝ)-1:=by push_cast;ring
  apply certified_of_escape (N:=1) le_rfl (by rw [hz];exact cut_gt_one hqr)
  apply vertical_escape_of_margins (k:=2*q-1) (cut_gt_one hqr) _ _ hz
  · simpa [hk] using hA
  · convert hB using 1
    rw [hk]
    ring

theorem lower_vertical_separator {h:ℕ} {q:ℤ} (hq:5≤q)
    (hl:q*(q-1)+1≤(h:ℤ)) (hu:(h:ℤ)≤q^2-3) :
    RightShapeArcs.HasRightArcsWith (h:ℤ) 1 (CertifiedDepth h 1) := by
  have hq3:3≤q:=by omega
  have hqr:(3:ℝ)≤q:=by exact_mod_cast hq3
  have hh:1≤h:=by
    have : (1:ℤ)≤h:=by nlinarith
    exact_mod_cast this
  have hur:(h:ℝ)≤(q:ℝ)^2-3:=by exact_mod_cast hu
  apply of_line (cut_gt_one hqr)
    (fun z hz=>⟨cut_not_mem_core hh hq3 hur hz,cut_depth hq3 hur hz⟩)
    (eta_mem_core hq3 hl)
  exact cut_lt_add_half hqr

theorem vertical_family (h q:ℤ) (hq:5≤q) (hl:q*(q-1)+1≤h) (hu:h≤q^2-3) :
    ShapeBarrierFamilies.HasBarrierFamily h 2 4 (CertifiedDepth h.toNat 1) := by
  have hh:0≤h:=by nlinarith
  have hc:(h.toNat:ℤ)=h:=Int.toNat_of_nonneg hh
  have H:=lower_vertical_separator (h:=h.toNat) hq (hc ▸ hl) (hc ▸ hu)
  have H':RightShapeArcs.HasRightArcsWith h 1 (CertifiedDepth h.toNat 1):=by simpa only [hc] using H
  exact RightShapeArcs.to_family (fun _ hz=>certified_neg hz) (fun _ hz=>certified_inv hz) H'

theorem height_seven : ShapeBarrierFamilies.HasBarrierFamily 7 2 4 (CertifiedDepth 7 2) := by
  apply RightShapeArcs.to_family (k:=1) (fun _ hz=>certified_neg hz) (fun _ hz=>certified_inv hz)
  apply of_line (x:=16/5) (by norm_num)
    (fun z hz=>⟨HeightSevenSeparator.line_not_mem_core hz,
      certified_of_norm_escape (N:=2) le_rfl (by rw [hz];norm_num) (HeightSevenSeparator.line_escape hz)⟩)
    (eta_mem_core (h:=7) (q:=3) (by norm_num) (by norm_num))
  norm_num [eta]

theorem height_thirteen : ShapeBarrierFamilies.HasBarrierFamily 13 2 4 (CertifiedDepth 13 1) := by
  apply RightShapeArcs.to_family (k:=1) (fun _ hz=>certified_neg hz) (fun _ hz=>certified_inv hz)
  apply of_line (cut_gt_one (by norm_num:(3:ℝ)≤4))
    (fun z hz=>⟨cut_not_mem_core (by decide:1≤13) (q:=4) (by norm_num) (by norm_num) hz,
      cut_depth (h:=13) (q:=4) (by norm_num) (by norm_num) hz⟩)
    (eta_mem_core (h:=13) (q:=4) (by norm_num) (by norm_num))
  exact cut_lt_add_half (by norm_num:(3:ℝ)≤4)

end ArithmeticTopology.VerticalShapeArcs
#print axioms ArithmeticTopology.VerticalShapeArcs.cut_depth
#print axioms ArithmeticTopology.VerticalShapeArcs.vertical_family
#print axioms ArithmeticTopology.VerticalShapeArcs.height_seven
#print axioms ArithmeticTopology.VerticalShapeArcs.height_thirteen
