import ArithmeticTopology.FiveClopenPieces
import ArithmeticTopology.ExteriorComponentCollar

noncomputable section
open Set
namespace ArithmeticTopology.ThreeExteriorPieces
open AntennaDeformation FiveClopenPieces

theorem three_piece_partition {s u:Set ℂ} (hsneg:∀z∈s,-z∈s)
    (hu:IsOpen u) (hf:Disjoint (frontier u) s)
    (hur:u⊆{z:ℂ | 1<z.re}) {z c:ℂ} (hz:z∈s) (hzu:z∈u)
    (hc:c∈s) (hcu:c∉u) (hcmu:-c∉u) :
    ∃P:Fin 3→Set s,(∀i,IsClopen (P i) ∧ (P i).Nonempty) ∧
      (∀i j,i≠j→Disjoint (P i) (P j)) ∧ (⋃i,P i)=univ := by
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
  refine ⟨P,?_,?_,?_⟩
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

theorem nonpronic_three_clopen_pieces {h:ℕ} (hh:1≤h)
    (hn:¬∃q:ℕ,2≤q ∧ h=q*(q-1)) :
    ∃P:Fin 3→Set (exteriorCore (h:ℤ)),
      (∀i,IsClopen (P i) ∧ (P i).Nonempty) ∧
      (∀i j,i≠j→Disjoint (P i) (P j)) ∧ (⋃i,P i)=univ := by
  obtain ⟨u,hu,hf,hur,z,hz,hzu⟩:=MainComponentBound.right_separator h hh
    (by rwa [Classification.connectedHeight_nat_iff])
  let c:ℂ:=(4/3:ℂ)*Complex.I
  have hcn:‖c‖=(4/3:ℝ) := by simp [c,norm_mul]
  have hcr:c.re=0 := by norm_num [c]
  have hc:c∈exteriorCore (h:ℤ) := by
    refine ⟨interior_subset (WholePlaneGeometry.annulus_mem_interior_core hh ?_ ?_),?_⟩
    · rw [hcn]
      have hH:1<(h:ℝ)+1 := by exact_mod_cast (show 1<h+1 by omega)
      have hi:=inv_lt_one_of_one_lt₀ hH
      nlinarith
    · rw [hcn]
      have hhR:(1:ℝ)≤h := by exact_mod_cast hh
      nlinarith
    · change 1<‖c‖
      rw [hcn]
      norm_num
  refine three_piece_partition
    (fun w hw=>⟨RootSymmetry.core_neg_mem hw.1,by simpa using hw.2⟩)
    hu (hf.mono_right (fun _ hw=>hw.1)) hur
    ⟨hz,(hur hzu).trans_le (Complex.re_le_norm z)⟩ hzu hc ?_ ?_
  · intro H
    have H':=hur H
    change 1<c.re at H'
    rw [hcr] at H'
    linarith
  · intro H
    have H':=hur H
    change 1< -c.re at H'
    rw [hcr] at H'
    linarith

theorem nonpronic_three_exterior_components {h:ℕ} (hh:1≤h)
    (hn:¬∃q:ℕ,2≤q ∧ h=q*(q-1)) :
    ∃p:Fin 3→ℂ,(∀i,p i∈exteriorCore (h:ℤ)) ∧
      Function.Injective (fun i=>connectedComponentIn (exteriorCore (h:ℤ)) (p i)) := by
  obtain ⟨P,hP,hdis,_⟩:=nonpronic_three_clopen_pieces hh hn
  exact components_of_nonempty_clopen_pieces hP hdis

end ArithmeticTopology.ThreeExteriorPieces
#print axioms ArithmeticTopology.ThreeExteriorPieces.three_piece_partition
#print axioms ArithmeticTopology.ThreeExteriorPieces.nonpronic_three_clopen_pieces
#print axioms ArithmeticTopology.ThreeExteriorPieces.nonpronic_three_exterior_components
