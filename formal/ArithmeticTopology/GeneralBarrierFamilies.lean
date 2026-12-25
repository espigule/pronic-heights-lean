import ArithmeticTopology.ProperDepthSeparators
import ArithmeticTopology.BoundedDepthSeparators
import ArithmeticTopology.FiniteAlgebraicBarriers
import ArithmeticTopology.VerticalDepthArcs

noncomputable section
namespace ArithmeticTopology.GeneralBarrierFamilies
open BarrierFamilies

theorem family_mono_extra {h:ℤ} {E G:ℕ} {extra other:ℂ→Prop}
    (hm:∀z,extra z → other z) (hf:HasBarrierFamily h E G extra) :
    HasBarrierFamily h E G other := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩:=hf
  exact ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,
    fun a ha z hz=>⟨(heE a ha z hz).1,hm z (heE a ha z hz).2⟩,
    fun a ha z hz=>⟨(heG a ha z hz).1,hm z (heG a ha z hz).2⟩,hc⟩

theorem family_mono_depth {h:ℤ} {E G a b:ℕ} (hab:a≤b)
    (hf:HasBarrierFamily h E G (CertifiedDepth h.toNat a)) :
    HasBarrierFamily h E G (CertifiedDepth h.toNat b) :=
  family_mono_extra (fun _ hz=>certified_mono_depth hab hz) hf

theorem proper_family (h q:ℤ) (hq:5≤q) (hl:q^2+1≤h) (hu:h≤q*(q+1)-1) :
    HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) := by
  apply family_mono_counts (E:=10) (G:=20) (by norm_num) (by norm_num)
  exact RightDepthArcs.to_family (fun _ hz=>certified_neg hz) (fun _ hz=>certified_inv hz)
    (ProperDepthSeparators.proper_family h q hq hl hu)

theorem fixed_five_family {h:ℤ} (hl:17≤h) (hu:h≤19) :
    HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) := by
  apply family_mono_counts (E:=10) (G:=20) (by norm_num) (by norm_num)
  exact RightDepthArcs.to_family (fun _ hz=>certified_neg hz) (fun _ hz=>certified_inv hz)
    (ProperDepthSeparators.fixed_five_separator hl hu)

theorem bounded_family (h q:ℤ) (hq:5≤q) (hl:q^2-2≤h) (hu:h≤q^2) :
    HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) := by
  by_cases hq22:22≤q
  · apply family_mono_counts (E:=8) (G:=16) (by norm_num) (by norm_num)
    exact RightDepthArcs.to_family (fun _ hz=>certified_neg hz) (fun _ hz=>certified_inv hz)
      (BoundedDepthSeparators.bounded_large h q hq22 hl hu)
  · exact FiniteAlgebraicBarriers.bounded_family hq (by omega) hl hu

theorem vertical_family (h q:ℤ) (hq:5≤q) (hl:q*(q-1)+1≤h) (hu:h≤q^2-3) :
    HasBarrierFamily h 16 32 (CertifiedDepth h.toNat 6) := by
  apply family_mono_counts (E:=2) (G:=4) (by norm_num) (by norm_num)
  exact family_mono_depth (by norm_num:1≤6) (VerticalDepthArcs.vertical_family h q hq hl hu)

theorem height_seven : HasBarrierFamily 7 16 32 (CertifiedDepth 7 6) := by
  apply family_mono_counts (E:=2) (G:=4) (by norm_num) (by norm_num)
  exact family_mono_depth (by norm_num:2≤6) VerticalDepthArcs.height_seven

end ArithmeticTopology.GeneralBarrierFamilies
#print axioms ArithmeticTopology.GeneralBarrierFamilies.proper_family
#print axioms ArithmeticTopology.GeneralBarrierFamilies.bounded_family
#print axioms ArithmeticTopology.GeneralBarrierFamilies.vertical_family
