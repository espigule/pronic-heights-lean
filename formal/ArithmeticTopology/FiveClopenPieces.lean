import ArithmeticTopology.MainComponentBound
import Mathlib.Topology.Clopen

/-! Literal finite relatively clopen partitions supplied by the actual right
separators. No local connectedness or finiteness of components is assumed. -/
noncomputable section
open Set
namespace ArithmeticTopology.FiveClopenPieces

/-- Pairwise disjoint nonempty relatively clopen pieces give distinct actual
ambient connected components, even without exhausting the set. -/
theorem components_of_nonempty_clopen_pieces {I:Type*} {s:Set ℂ}
    {P:I→Set s} (hP:∀i,IsClopen (P i) ∧ (P i).Nonempty)
    (hdis:∀i j,i≠j→Disjoint (P i) (P j)) :
    ∃p:I→ℂ,(∀i,p i∈s) ∧ Function.Injective (fun i=>connectedComponentIn s (p i)) := by
  let p:I→s := fun i=>Classical.choose (hP i).2
  have hp i:p i∈P i := Classical.choose_spec (hP i).2
  refine ⟨fun i=>(p i).val,fun i=>(p i).property,?_⟩
  intro i j he
  by_contra hij
  change connectedComponentIn s (p i).val=connectedComponentIn s (p j).val at he
  have hm:(p j).val∈connectedComponentIn s (p i).val := by
    rw [he]
    exact mem_connectedComponentIn (p j).property
  rw [connectedComponentIn_eq_image (p i).property] at hm
  obtain ⟨w,hw,hwe⟩ := hm
  have hw':w=p j := Subtype.ext hwe
  have hji:p j∈P i := hw' ▸ (hP i).1.connectedComponent_subset (hp i) hw
  exact Set.disjoint_left.mp (hdis i j hij) hji (hp j)

theorem preimage_clopen {s u:Set ℂ} (hu:IsOpen u)
    (hf:Disjoint (frontier u) s) {f:s→ℂ} (hc:Continuous f) (hm:∀z,f z∈s) :
    IsClopen (f ⁻¹' u) := by
  refine ⟨?_,hu.preimage hc⟩
  have he:f ⁻¹' u = f ⁻¹' closure u := by
    ext z
    constructor
    · exact fun hz=>subset_closure hz
    · intro hz
      by_contra hn
      have hfront:f z∈frontier u := by
        rw [frontier,hu.interior_eq]
        exact ⟨hz,hn⟩
      exact Set.disjoint_left.mp hf hfront (hm z)
  rw [he]
  exact isClosed_closure.preimage hc

theorem five_piece_partition {s u:Set ℂ} (hs0:(0:ℂ)∉s) (hs1:(1:ℂ)∈s)
    (hsneg:∀z∈s,-z∈s) (hsinv:∀z∈s,z⁻¹∈s)
    (hu:IsOpen u) (hf:Disjoint (frontier u) s)
    (hur:u⊆{z:ℂ | 1<z.re}) {z:ℂ} (hz:z∈s) (hzu:z∈u) :
    ∃ P:Fin 5→Set s, (∀i,IsClopen (P i) ∧ (P i).Nonempty) ∧
      (∀i j,i≠j→Disjoint (P i) (P j)) ∧ (⋃i,P i)=univ := by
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
  refine ⟨P,?_,?_,?_⟩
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

theorem nonpronic_five_clopen_pieces {h:ℕ} (hh:1≤h)
    (hn:¬∃q:ℕ,2≤q ∧ h=q*(q-1)) :
    ∃ P:Fin 5→Set (coreClosure (h:ℤ)),
      (∀i,IsClopen (P i) ∧ (P i).Nonempty) ∧
      (∀i j,i≠j→Disjoint (P i) (P j)) ∧ (⋃i,P i)=univ := by
  obtain ⟨u,hu,hf,hur,z,hz,hzu⟩ := MainComponentBound.right_separator h hh
    (by rwa [Classification.connectedHeight_nat_iff])
  exact five_piece_partition
    (Classification.zero_not_mem_core (by positivity))
    (GeometricInputs.unit_circle_subset_coreClosure (by exact_mod_cast hh) (by simp))
    (fun _ hw=>RootSymmetry.core_neg_mem hw)
    (fun w hw=>(coreClosure_inv_iff (h:ℤ) w).mpr hw) hu hf hur hz hzu

end ArithmeticTopology.FiveClopenPieces
#print axioms ArithmeticTopology.FiveClopenPieces.components_of_nonempty_clopen_pieces
#print axioms ArithmeticTopology.FiveClopenPieces.preimage_clopen
#print axioms ArithmeticTopology.FiveClopenPieces.five_piece_partition
#print axioms ArithmeticTopology.FiveClopenPieces.nonpronic_five_clopen_pieces
