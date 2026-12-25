import ArithmeticTopology.ParameterConnectedness
import ArithmeticTopology.ExteriorComponentCollar
import ArithmeticTopology.HeightSevenSeparator
import ArithmeticTopology.UniformVerticalSeparator
import ArithmeticTopology.RootSymmetry

noncomputable section
open Set
namespace ArithmeticTopology.HeightSevenCutPoints
open AntennaDeformation AntennaRetraction ExteriorComponentCollar

private theorem push_roots {h:ℕ} (hh:1≤h) {r:ℝ} (hr:1<r) (hR:r≤4/3)
    {z:ℂ} (hz:z∈closedExteriorRoots (h:ℤ)) : push r z∈exteriorRoots (h:ℤ) := by
  have hz0:z≠0:=by
    intro he
    have hn : (1:ℝ)≤‖z‖ := hz.2
    norm_num [he] at hn
  by_cases hn:r≤‖z‖
  · rw [push_fixed hz0 hn]
    exact ⟨hz.1,hr.trans_le hn⟩
  · have he:‖push r z‖=r:=(push_norm (by linarith) hz0).trans (max_eq_left (le_of_not_ge hn))
    refine ⟨GeometricInputs.core_subset_rootClosure _ (interior_subset
      (WholePlaneGeometry.annulus_mem_interior_core hh ?_ ?_)),by simpa [he] using hr⟩
    · have hH:1<(h:ℝ)+1:=by exact_mod_cast (show 1<h+1 by omega)
      have hi:=inv_lt_one_of_one_lt₀ hH
      rw [he]
      nlinarith
    · have hhR:(1:ℝ)≤h:=by exact_mod_cast hh
      rw [he]
      nlinarith

/-- Removing the unit-circle boundary leaves the actual exterior root locus
connected, because the common annular collar permits an outward push. -/
theorem exterior_roots_connected {h:ℕ} (hh:1≤h) : IsConnected (exteriorRoots (h:ℤ)) := by
  have H:=ParameterConnectedness.closedExteriorRoots_connected hh
  constructor
  · obtain ⟨z,hz⟩:=H.nonempty
    exact ⟨push (4/3) z,push_roots hh (by norm_num) le_rfl hz⟩
  · apply isPreconnected_of_forall_pair
    intro x hx y hy
    let r:ℝ:=(1+min (4/3) (min ‖x‖ ‖y‖))/2
    have hm:1<min (4/3:ℝ) (min ‖x‖ ‖y‖):=lt_min (by norm_num) (lt_min hx.2 hy.2)
    have hr:1<r:=by dsimp [r];linarith
    have hrm:r≤min (4/3) (min ‖x‖ ‖y‖):=by dsimp [r];linarith
    have hR:r≤4/3:=hrm.trans (min_le_left _ _)
    have hrx:r≤‖x‖:=hrm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hry:r≤‖y‖:=hrm.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hx0:x≠0:=norm_pos_iff.mp (zero_lt_one.trans hx.2)
    have hy0:y≠0:=norm_pos_iff.mp (zero_lt_one.trans hy.2)
    refine ⟨push r '' closedExteriorRoots (h:ℤ),?_,
      ⟨x,⟨hx.1,show 1≤‖x‖ from hx.2.le⟩,push_fixed hx0 hrx⟩,
      ⟨y,⟨hy.1,show 1≤‖y‖ from hy.2.le⟩,push_fixed hy0 hry⟩,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact push_roots hh hr hR hz
    · exact H.isPreconnected.image (push r) (push_continuous (by simp [closedExteriorRoots]) r)

/-- A cut of a connected locus with nonreal points on both sides is
nonterminal in the precise sense used in the manuscript. -/
def NonterminalRealCut (s:Set ℂ) (x:ℝ) : Prop :=
  IsConnected s ∧ (x:ℂ)∈s ∧ ¬IsPreconnected (s\{(x:ℂ)}) ∧
    ∃z w:ℂ,z∈s ∧ w∈s ∧ z.im≠0 ∧ w.im≠0 ∧ z.re<x ∧ x<w.re

theorem nonterminal_of_line {s:Set ℂ} {x:ℝ} (hconn:IsConnected s) (hc:(x:ℂ)∈s)
    (hline:∀z∈s,z.re=x→z=(x:ℂ)) {z w:ℂ} (hz:z∈s) (hw:w∈s)
    (hzi:z.im≠0) (hwi:w.im≠0) (hzx:z.re<x) (hxw:x<w.re) : NonterminalRealCut s x := by
  refine ⟨hconn,hc,?_,z,w,hz,hw,hzi,hwi,hzx,hxw⟩
  intro hp
  let L:Set ℂ:={z|z.re<x}
  let R:Set ℂ:={z|x<z.re}
  have hcover:s\{(x:ℂ)}⊆L∪R:=by
    intro a ha
    have hn:a.re≠x:=fun he=>ha.2 (hline a ha.1 he)
    exact lt_or_gt_of_ne hn
  have hz0:z≠(x:ℂ):=by intro he;have H:=congrArg Complex.re he;simp at H;linarith
  have hw0:w≠(x:ℂ):=by intro he;have H:=congrArg Complex.re he;simp at H;linarith
  obtain ⟨a,_,hL,hR⟩:=hp L R (isOpen_lt Complex.continuous_re continuous_const)
    (isOpen_lt continuous_const Complex.continuous_re) hcover ⟨z,⟨hz,hz0⟩,hzx⟩ ⟨w,⟨hw,hw0⟩,hxw⟩
  change a.re<x at hL
  change x<a.re at hR
  linarith

theorem lines_excluded {z:ℂ} (hz:z.re=16/5 ∨ z.re= -16/5) : z∉coreClosure 7 := by
  rcases hz with hz|hz
  · exact HeightSevenSeparator.line_not_mem_core hz
  · intro hc
    apply HeightSevenSeparator.line_not_mem_core (c:=-z) (by simp only [Complex.neg_re,hz];ring)
    exact RootSymmetry.core_neg_mem hc

theorem height_seven_nonterminal_cuts :
    NonterminalRealCut (exteriorRoots 7) (16/5) ∧ NonterminalRealCut (exteriorRoots 7) (-16/5) := by
  let c:ℂ:=(4/3:ℂ)*Complex.I
  have hcn:‖c‖=(4/3:ℝ):=by simp [c,norm_mul]
  have hc:c∈exteriorRoots 7:=by
    refine ⟨GeometricInputs.core_subset_rootClosure _ (interior_subset
      (WholePlaneGeometry.annulus_mem_interior_core (by norm_num:1≤(7:ℕ)) ?_ ?_)),?_⟩
    · rw [hcn];norm_num
    · rw [hcn];norm_num
    · change 1<‖c‖
      rw [hcn];norm_num
  have hci:c.im≠0:=by norm_num [c]
  let e:=UniformVerticalSeparator.eta 3
  have he:e∈exteriorRoots 7:=⟨GeometricInputs.core_subset_rootClosure _
    (UniformVerticalSeparator.eta_mem_core (by norm_num:3≤(3:ℤ)) (by norm_num)),
    UniformVerticalSeparator.eta_norm_gt_one (by norm_num:3≤(3:ℤ))⟩
  have hei:e.im≠0:=UniformVerticalSeparator.eta_im_ne_zero _
  have hcontact (x:ℝ) (hx:x=16/5∨x= -16/5) : (x:ℂ)∈exteriorRoots 7:=by
    rcases hx with rfl|rfl
    all_goals
      refine ⟨(RealSlice.real_rootClosure_iff (by norm_num:1≤(7:ℕ)) _).mpr (Or.inr ?_),?_⟩
      · norm_num [abs_of_pos,abs_neg]
      · norm_num
  have hline (x:ℝ) (hx:x=16/5∨x= -16/5) : ∀z∈exteriorRoots 7,z.re=x→z=(x:ℂ):=by
    intro z hz hzx
    have hzi:z.im=0:=by
      apply Classical.byContradiction
      intro hn
      exact lines_excluded (hx.elim (fun h=>Or.inl (hzx.trans h)) (fun h=>Or.inr (hzx.trans h)))
        (GeometricInputs.nonreal_rootClosure_mem_core hz.1 hn)
    apply Complex.ext
    · simpa using hzx
    · simpa using hzi
  constructor
  · exact nonterminal_of_line (exterior_roots_connected (by norm_num:1≤(7:ℕ)))
      (hcontact _ (Or.inl rfl)) (hline _ (Or.inl rfl)) hc he hci hei
      (by norm_num [c]) (by norm_num [e,UniformVerticalSeparator.eta])
  · have hen:-e∈exteriorRoots 7:=⟨closure_mono (show (fun z:ℂ=>-z) '' rootSet 7⊆rootSet 7 from by
      rintro _ ⟨z,hz,rfl⟩
      exact RootSymmetry.root_neg_mem hz) (mem_closure_image continuous_neg.continuousAt he.1),by simpa using he.2⟩
    exact nonterminal_of_line (exterior_roots_connected (by norm_num:1≤(7:ℕ)))
      (hcontact _ (Or.inr rfl)) (hline _ (Or.inr rfl)) hen hc (by simpa using hei) hci
      (by norm_num [e,UniformVerticalSeparator.eta]) (by norm_num [c])

end ArithmeticTopology.HeightSevenCutPoints
#print axioms ArithmeticTopology.HeightSevenCutPoints.exterior_roots_connected
#print axioms ArithmeticTopology.HeightSevenCutPoints.height_seven_nonterminal_cuts
