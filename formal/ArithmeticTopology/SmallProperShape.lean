import ArithmeticTopology.RightShapeArcs
import ArithmeticTopology.HeightTenWitness
import ArithmeticTopology.ExactCertificateDepths
import ArithmeticTopology.DepthHeightMonotonicity

noncomputable section
open Set
namespace ArithmeticTopology.SmallProperShape
open HeightTenWitness BoundedEscapeChecker BentGraphSeparatorGeometry
open BarrierFamilies ExactCertificateDepths

private theorem pair_of_escape {z:ℂ}
    (he:∃N≤6,1<z.re ∧ CorePrefixExclusion.Escapes 11 z N (2*z.re,1)) :
    z∉coreClosure 11 ∧ CertifiedDepth 11 6 z := by
  obtain ⟨N,hN,hr,he⟩:=he
  exact ⟨CorePrefixExclusion.escapes_not_mem_core (by norm_num) hr he,
    certified_of_escape hN hr he⟩

private theorem pair_mono {h:ℤ} (hu:h≤11) {z:ℂ}
    (hz:z∉coreClosure 11 ∧ CertifiedDepth 11 6 z) :
    z∉coreClosure h ∧ CertifiedDepth h.toNat 6 z :=
  ⟨fun hh=>hz.1 (coreClosure_mono hu hh),
    DepthHeightMonotonicity.certified_mono_height (by omega) hz.2⟩

theorem upper_tail_depth {z:ℂ} (hT:2≤z.im^2) (hx:z.re=upperGraph (z.im^2)) :
    CertifiedDepth 11 6 z := by
  apply certified_of_radial
  change 1+Real.sqrt (11:ℝ)<‖z‖
  have hre:=Complex.re_le_norm z
  have hs:=Real.sq_sqrt (by norm_num:(0:ℝ)≤11)
  have hs0:=Real.sqrt_nonneg (11:ℝ)
  dsimp [upperGraph] at hx
  nlinarith

theorem right_arcs (h:ℤ) (hl:10≤h) (hu:h≤11) :
    RightShapeArcs.HasRightArcsWith h 5 (CertifiedDepth h.toNat 6) := by
  obtain ⟨c,hc,hx⟩:=exists_outer_witness
  refine RightShapeArcs.of_bent
    (A:=lowerGraph) (B:=upperGraph) (T:=1/16)
    (a:=24809/6400) (b:=3/8) (c:=1243/320) (d:=1/4)
    (fun _=>rfl) (fun t=>by unfold upperGraph;ring) (by norm_num) ?_ ?_ ?_ ?_
    (by norm_num [lowerGraph]) (by norm_num) (coreClosure_mono hl hc) (Or.inr hx) ?_
  · intro t ht
    dsimp [lowerGraph,upperGraph]
    linarith [ht.2]
  · intro z hT hz
    apply pair_mono hu
    apply pair_of_escape
    apply SmallSeparatorProper12_arc0_escapes (t:=16*z.im^2)
      ⟨by nlinarith [sq_nonneg z.im],by linarith⟩
    · rw [hz];norm_num [lowerGraph,arcX,SmallSeparatorProper12.arc0];ring
    · norm_num [arcT,SmallSeparatorProper12.arc0];ring
  · intro z hT hL hR
    apply pair_mono hu
    apply pair_of_escape
    apply SmallSeparatorProper12_arc1_escapes (t:=(z.re-24959/6400)/(1/6400))
      ⟨by dsimp [lowerGraph] at hL;nlinarith,by dsimp [upperGraph] at hR;nlinarith⟩
    · norm_num [arcX,SmallSeparatorProper12.arc1];ring
    · simpa [arcT,SmallSeparatorProper12.arc1] using hT
  · intro z hT hz
    apply pair_mono hu
    by_cases hsmall:z.im^2≤2
    · apply pair_of_escape
      apply SmallSeparatorProper12_arc2_escapes (t:=(z.im^2-1/16)/(31/16))
        ⟨by nlinarith,by nlinarith⟩
      · rw [hz];norm_num [upperGraph,arcX,SmallSeparatorProper12.arc2];ring
      · norm_num [arcT,SmallSeparatorProper12.arc2];ring
    · exact ⟨upper_tail_excluded (by linarith) hz,upper_tail_depth (by linarith) hz⟩
  · intro z hz
    rcases hz with hL|hU
    · dsimp [lowerGraph] at hL
      have hp:=sq_nonneg z.im
      change 1<z.re
      linarith [hL.2]
    · dsimp [upperGraph] at hU
      have hp:=sq_nonneg z.im
      change 1<z.re
      linarith

theorem height_ten_eleven (h:ℤ) (hl:10≤h) (hu:h≤11) :
    ShapeBarrierFamilies.HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) := by
  apply ShapeBarrierFamilies.family_mono_counts (E:=10) (G:=20) (by norm_num) (by norm_num)
  exact RightShapeArcs.to_family (fun _ hz=>certified_neg hz) (fun _ hz=>certified_inv hz)
    (right_arcs h hl hu)

end ArithmeticTopology.SmallProperShape
#print axioms ArithmeticTopology.SmallProperShape.upper_tail_depth
#print axioms ArithmeticTopology.SmallProperShape.right_arcs
#print axioms ArithmeticTopology.SmallProperShape.height_ten_eleven
