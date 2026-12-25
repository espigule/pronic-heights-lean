import ArithmeticTopology.ExteriorAntennaGeometry

noncomputable section
open Set
namespace ArithmeticTopology.ExteriorAntennaGeometry
open AntennaDeformation

def leftAntenna (h:ℕ) (a:ℝ) : Set ℂ := Complex.ofReal '' Ico (-(h:ℝ)-1) (-a)
def rightAntenna (h:ℕ) (a:ℝ) : Set ℂ := Complex.ofReal '' Ioc a ((h:ℝ)+1)

theorem disjoint_partition {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    exteriorRoots (h:ℤ) = exteriorCore (h:ℤ) ∪ leftAntenna h a ∪ rightAntenna h a ∧
    Disjoint (exteriorCore (h:ℤ)) (leftAntenna h a) ∧
    Disjoint (exteriorCore (h:ℤ)) (rightAntenna h a) ∧
    Disjoint (leftAntenna h a) (rightAntenna h a) := by
  have he:exteriorRoots (h:ℤ)\exteriorCore (h:ℤ)=leftAntenna h a∪rightAntenna h a:=by
    rw [two_attachments hh ha hp,Set.image_union]
    rfl
  have hsub:exteriorCore (h:ℤ)⊆exteriorRoots (h:ℤ):=fun z hz=>
    ⟨GeometricInputs.core_subset_rootClosure _ hz.1,hz.2⟩
  have hd:Disjoint (exteriorCore (h:ℤ)) (leftAntenna h a∪rightAntenna h a):=by
    rw [←he]
    exact Set.disjoint_left.mpr (fun _ hc hd=>hd.2 hc)
  refine ⟨?_,(disjoint_union_right.mp hd).1,(disjoint_union_right.mp hd).2,?_⟩
  · ext z
    constructor
    · intro hz
      by_cases hc:z∈exteriorCore (h:ℤ)
      · exact Or.inl (Or.inl hc)
      · have hm:z∈leftAntenna h a∪rightAntenna h a:=he ▸ ⟨hz,hc⟩
        rcases hm with hl|hr
        · exact Or.inl (Or.inr hl)
        · exact Or.inr hr
    · rintro ((hc|hl)|hr)
      · exact hsub hc
      · exact (show z∈exteriorRoots (h:ℤ)\exteriorCore (h:ℤ) from he.symm ▸ Or.inl hl).1
      · exact (show z∈exteriorRoots (h:ℤ)\exteriorCore (h:ℤ) from he.symm ▸ Or.inr hr).1
  · apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,rfl⟩ ⟨y,hy,heq⟩
    have hxy:y=x:=Complex.ofReal_injective heq
    have hx':x< -a:=hx.2
    have hy':a<y:=hy.1
    linarith

end ArithmeticTopology.ExteriorAntennaGeometry
#print axioms ArithmeticTopology.ExteriorAntennaGeometry.disjoint_partition
