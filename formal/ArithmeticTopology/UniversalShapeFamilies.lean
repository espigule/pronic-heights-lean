import ArithmeticTopology.GeneralShapeFamilies
import ArithmeticTopology.SmallProperShape
import ArithmeticTopology.MainComponentBound

noncomputable section
namespace ArithmeticTopology.UniversalShapeFamilies
open BarrierFamilies Classification GeneralShapeFamilies

def exteriorArcBound (h:ℕ) : ℕ := if h=1 then 36 else 16
def globalArcBound (h:ℕ) : ℕ := if h=1 then 72 else 32
def symbolicDepthBound (h:ℕ) : ℕ := if h=1 then 35 else if h≤5 then 7 else 6

theorem small_ordinary_family (h:ℕ) (hl:7≤h) (hu:h<20)
    (hn:¬ConnectedHeight (h:ℤ)) : ShapeBarrierFamilies.HasBarrierFamily (h:ℤ) 16 32 (CertifiedDepth h 6) := by
  by_cases h17:17≤h
  · simpa only [Int.toNat_natCast] using
      fixed_five_family (h:=(h:ℤ)) (by exact_mod_cast h17) (by exact_mod_cast (show h≤19 by omega))
  have h12:h≠12:=by
    intro he
    exact hn ⟨4,by norm_num,by simp [he]⟩
  have he:h=7∨h=8∨h=9∨(10≤h∧h≤11)∨h=13∨h=14∨h=15∨h=16:=by omega
  rcases he with rfl|rfl|rfl|he|rfl|rfl|rfl|rfl
  · exact height_seven
  · exact FiniteShapeBarriers.medium_family (by omega)
  · exact FiniteShapeBarriers.medium_family (by omega)
  · simpa only [Int.toNat_natCast] using SmallProperShape.height_ten_eleven (h:=(h:ℤ))
      (by exact_mod_cast he.1) (by exact_mod_cast he.2)
  · exact FiniteShapeBarriers.medium_family (by omega)
  · exact FiniteShapeBarriers.medium_family (by omega)
  · exact FiniteShapeBarriers.medium_family (by omega)
  · exact FiniteShapeBarriers.medium_family (by omega)

theorem ordinary_family (h:ℕ) (hh:7≤h) (hn:¬ConnectedHeight (h:ℤ)) :
    ShapeBarrierFamilies.HasBarrierFamily (h:ℤ) 16 32 (CertifiedDepth h 6) := by
  by_cases hsmall:h<20
  · exact small_ordinary_family h hh hsmall hn
  · obtain ⟨q,⟨hq,hl,hu⟩,_⟩:=exists_unique_large_pronic_gap (by omega) hn
    have hqz:(5:ℤ)≤q:=by exact_mod_cast hq
    have hlz:(q:ℤ)*((q:ℤ)-1)<(h:ℤ):=by
      have hcast:((q*(q-1):ℕ):ℤ)=(q:ℤ)*((q:ℤ)-1):=by
        rw [Nat.cast_mul,Nat.cast_sub (by omega:1≤q)]
        norm_num
      rw [←hcast]
      exact_mod_cast hl
    have huz:(h:ℤ)<(q:ℤ)*((q:ℤ)+1):=by exact_mod_cast hu
    rcases separator_ranges_exhaust_gap hlz huz with hr|hr|hr
    · simpa only [Int.toNat_natCast] using vertical_family h q hqz hr.1 hr.2
    · simpa only [Int.toNat_natCast] using bounded_family h q hqz hr.1 hr.2
    · simpa only [Int.toNat_natCast] using proper_family h q hqz hr.1 hr.2

theorem all_families (h:ℕ) (hh:1≤h) (hn:¬ConnectedHeight (h:ℤ)) :
    ShapeBarrierFamilies.HasBarrierFamily (h:ℤ) (exteriorArcBound h) (globalArcBound h)
      (CertifiedDepth h (symbolicDepthBound h)) := by
  by_cases h1:h=1
  · subst h
    exact FiniteShapeBarriers.binary_family
  by_cases h5:h≤5
  · have h2:h≠2:=by
      intro he
      exact hn ⟨2,by norm_num,by simp [he]⟩
    have hcases:(h:ℤ)=3∨(h:ℤ)=4∨(h:ℤ)=5:=by omega
    simpa only [exteriorArcBound,globalArcBound,symbolicDepthBound,if_neg h1,if_pos h5,Int.toNat_natCast] using
      FiniteShapeBarriers.small_family hcases
  · have h6:h≠6:=by
      intro he
      exact hn ⟨3,by norm_num,by simp [he]⟩
    simpa only [exteriorArcBound,globalArcBound,symbolicDepthBound,if_neg h1,if_neg h5] using
      ordinary_family h (by omega) hn

/-- Literal universal barrier complexity, with actual arc lists and the same
open separator retained throughout all three independent complexity bounds. -/
theorem nonpronic_family (h:ℕ) (hh:1≤h)
    (hn:¬∃q:ℕ,2≤q∧h=q*(q-1)) :
    ShapeBarrierFamilies.HasBarrierFamily (h:ℤ) (exteriorArcBound h) (globalArcBound h)
      (CertifiedDepth h (symbolicDepthBound h)) :=
  all_families h hh (by rwa [connectedHeight_nat_iff])

end ArithmeticTopology.UniversalShapeFamilies
#print axioms ArithmeticTopology.UniversalShapeFamilies.nonpronic_family
#print axioms ArithmeticTopology.UniversalShapeFamilies.ordinary_family
