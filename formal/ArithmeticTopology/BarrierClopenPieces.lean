import ArithmeticTopology.BarrierFamilies
import ArithmeticTopology.ThreeExteriorPieces
noncomputable section
open Set
namespace ArithmeticTopology.BarrierClopenPieces
open FiveClopenPieces AntennaDeformation

def exteriorPieces (s u:Set ℂ) : Fin 3→Set s :=
  ![{w|w.val∈u},{w|-w.val∈u},({w|w.val∈u}∪{w|-w.val∈u})ᶜ]

def globalPieces (s u:Set ℂ) : Fin 5→Set s :=
  ![{w|w.val∈u},{w|-w.val∈u},{w|w.val⁻¹∈u},{w|-(w.val⁻¹)∈u},
    (({w|w.val∈u}∪{w|-w.val∈u})∪({w|w.val⁻¹∈u}∪{w|-(w.val⁻¹)∈u}))ᶜ]

def IsPartition {s:Set ℂ} {n:ℕ} (P:Fin n→Set s) : Prop :=
  (∀i,IsClopen (P i) ∧ (P i).Nonempty) ∧
    (∀i j,i≠j→Disjoint (P i) (P j)) ∧ (⋃i,P i)=univ

theorem global_partition {s u:Set ℂ} (hs0:(0:ℂ)∉s) (hs1:(1:ℂ)∈s)
    (hsneg:∀z∈s,-z∈s) (hsinv:∀z∈s,z⁻¹∈s)
    (hu:IsOpen u) (hf:Disjoint (frontier u) s)
    (hur:u⊆{z:ℂ | 1<z.re}) {z:ℂ} (hz:z∈s) (hzu:z∈u) :
    IsPartition (globalPieces s u) := by
  let A:Set s := {w | w.val∈u}
  let B:Set s := {w | -w.val∈u}
  let C:Set s := {w | w.val⁻¹∈u}
  let D:Set s := {w | -(w.val⁻¹)∈u}
  let R:Set s := ((A∪B)∪(C∪D))ᶜ
  have hA:IsClopen A := preimage_clopen hu hf continuous_subtype_val (fun w=>w.property)
  have hB:IsClopen B := preimage_clopen hu hf continuous_subtype_val.neg
    (fun w=>hsneg _ w.property)
  have hi:Continuous (fun w:s=>w.val⁻¹) :=
    continuous_subtype_val.inv₀ (fun w he=>hs0 (he ▸ w.property))
  have hC:IsClopen C := preimage_clopen hu hf hi (fun w=>hsinv _ w.property)
  have hD:IsClopen D := preimage_clopen hu hf hi.neg (fun w=>hsneg _ (hsinv _ w.property))
  have hR:IsClopen R := ((hA.union hB).union (hC.union hD)).compl
  have hn (w:ℂ) (hw:w∈u) : 1<‖w‖ := (hur hw).trans_le (Complex.re_le_norm w)
  have hAB:Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w ha hb
    have h1:=hur ha;have h2:=hur hb
    change 1<w.val.re at h1
    change 1< -w.val.re at h2
    linarith
  have hCD:Disjoint C D := by
    apply Set.disjoint_left.mpr
    intro w hc hd
    have h1:=hur hc;have h2:=hur hd
    change 1<(w.val⁻¹).re at h1
    change 1< -(w.val⁻¹).re at h2
    linarith
  have hAC:Disjoint A C := by
    apply Set.disjoint_left.mpr
    intro w ha hc
    have h1:=inv_lt_one_of_one_lt₀ (hn _ ha)
    have h2:=hn _ hc
    rw [norm_inv] at h2
    linarith
  have hAD:Disjoint A D := by
    apply Set.disjoint_left.mpr
    intro w ha hd
    have h1:=inv_lt_one_of_one_lt₀ (hn _ ha)
    have h2:=hn _ hd
    rw [norm_neg,norm_inv] at h2
    linarith
  have hBC:Disjoint B C := by
    apply Set.disjoint_left.mpr
    intro w hb hc
    have h1:=hn _ hb
    rw [norm_neg] at h1
    have h1':=inv_lt_one_of_one_lt₀ h1
    have h2:=hn _ hc
    rw [norm_inv] at h2
    linarith
  have hBD:Disjoint B D := by
    apply Set.disjoint_left.mpr
    intro w hb hd
    have h1:=hn _ hb
    rw [norm_neg] at h1
    have h1':=inv_lt_one_of_one_lt₀ h1
    have h2:=hn _ hd
    rw [norm_neg,norm_inv] at h2
    linarith
  have hAR:Disjoint A R := disjoint_compl_right.mono_left (fun _ hw=>Or.inl (Or.inl hw))
  have hBR:Disjoint B R := disjoint_compl_right.mono_left (fun _ hw=>Or.inl (Or.inr hw))
  have hCR:Disjoint C R := disjoint_compl_right.mono_left (fun _ hw=>Or.inr (Or.inl hw))
  have hDR:Disjoint D R := disjoint_compl_right.mono_left (fun _ hw=>Or.inr (Or.inr hw))
  have nA:A.Nonempty := ⟨⟨z,hz⟩,hzu⟩
  have nB:B.Nonempty := ⟨⟨-z,hsneg _ hz⟩,by simpa [B] using hzu⟩
  have nC:C.Nonempty := ⟨⟨z⁻¹,hsinv _ hz⟩,by simpa [C] using hzu⟩
  have nD:D.Nonempty := ⟨⟨-(z⁻¹),hsneg _ (hsinv _ hz)⟩,by simpa [D] using hzu⟩
  have h1u:(1:ℂ)∉u := by intro H;have H':=hur H;norm_num at H'
  have hm1u:(-1:ℂ)∉u := by intro H;have H':=hur H;norm_num at H'
  have nR:R.Nonempty := by
    refine ⟨⟨1,hs1⟩,?_⟩
    simp only [R,A,B,C,D,mem_compl_iff,mem_union,mem_setOf_eq,inv_one]
    exact fun H=>H.elim (fun H=>H.elim h1u hm1u) (fun H=>H.elim h1u hm1u)
  let P:Fin 5→Set s := ![A,B,C,D,R]
  change (∀i,IsClopen (P i) ∧ (P i).Nonempty) ∧
    (∀i j,i≠j→Disjoint (P i) (P j)) ∧ (⋃i,P i)=univ
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> dsimp [P]
    · exact ⟨hA,nA⟩
    · exact ⟨hB,nB⟩
    · exact ⟨hC,nC⟩
    · exact ⟨hD,nD⟩
    · exact ⟨hR,nR⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [P]
    all_goals first | exact (hij rfl).elim | assumption | (apply Disjoint.symm; assumption)
  · apply Set.eq_univ_of_forall
    intro w
    by_cases h:w∈(A∪B)∪(C∪D)
    · rcases h with (ha|hb)|(hc|hd)
      · exact mem_iUnion.mpr ⟨0,ha⟩
      · exact mem_iUnion.mpr ⟨1,hb⟩
      · exact mem_iUnion.mpr ⟨2,hc⟩
      · exact mem_iUnion.mpr ⟨3,hd⟩
    · exact mem_iUnion.mpr ⟨4,h⟩

theorem exterior_partition {s u:Set ℂ} (hsneg:∀z∈s,-z∈s)
    (hu:IsOpen u) (hf:Disjoint (frontier u) s)
    (hur:u⊆{z:ℂ | 1<z.re}) {z c:ℂ} (hz:z∈s) (hzu:z∈u)
    (hc:c∈s) (hcu:c∉u) (hcmu:-c∉u) :
    IsPartition (exteriorPieces s u) := by
  let A:Set s:={w|w.val∈u}
  let B:Set s:={w|-w.val∈u}
  let R:Set s:=(A∪B)ᶜ
  have hA:IsClopen A:=preimage_clopen hu hf continuous_subtype_val (fun w=>w.property)
  have hB:IsClopen B:=preimage_clopen hu hf continuous_subtype_val.neg (fun w=>hsneg _ w.property)
  have hR:IsClopen R:=(hA.union hB).compl
  have hAB:Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w ha hb
    have h1:=hur ha;have h2:=hur hb
    change 1<w.val.re at h1
    change 1< -w.val.re at h2
    linarith
  have hAR:Disjoint A R:=disjoint_compl_right.mono_left (fun _ hw=>Or.inl hw)
  have hBR:Disjoint B R:=disjoint_compl_right.mono_left (fun _ hw=>Or.inr hw)
  have nA:A.Nonempty:=⟨⟨z,hz⟩,hzu⟩
  have nB:B.Nonempty:=⟨⟨-z,hsneg _ hz⟩,by simpa [B] using hzu⟩
  have nR:R.Nonempty:=⟨⟨c,hc⟩,fun H=>H.elim hcu hcmu⟩
  let P:Fin 3→Set s:=![A,B,R]
  change (∀i,IsClopen (P i) ∧ (P i).Nonempty) ∧
    (∀i j,i≠j→Disjoint (P i) (P j)) ∧ (⋃i,P i)=univ
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> dsimp [P]
    · exact ⟨hA,nA⟩
    · exact ⟨hB,nB⟩
    · exact ⟨hR,nR⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [P]
    all_goals first | exact (hij rfl).elim | assumption | (apply Disjoint.symm; assumption)
  · apply Set.eq_univ_of_forall
    intro w
    by_cases h:w∈A∪B
    · rcases h with ha|hb
      · exact mem_iUnion.mpr ⟨0,ha⟩
      · exact mem_iUnion.mpr ⟨1,hb⟩
    · exact mem_iUnion.mpr ⟨2,h⟩

end ArithmeticTopology.BarrierClopenPieces
#print axioms ArithmeticTopology.BarrierClopenPieces.global_partition
#print axioms ArithmeticTopology.BarrierClopenPieces.exterior_partition
