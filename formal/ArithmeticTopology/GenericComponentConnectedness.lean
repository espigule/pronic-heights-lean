import ArithmeticTopology.GenericReciprocalFamilies
import Mathlib.Data.Set.Card

noncomputable section
open Set
namespace ArithmeticTopology.GenericComponentConnectedness
open GenericReciprocalFamilies

theorem components_eq_singleton_iff {S:Set ℂ} : components S={S} ↔ IsConnected S := by
  constructor
  · intro he
    have hm:S∈components S := by rw [he];simp
    obtain ⟨z,hz,hzS⟩:=hm
    rw [←hzS]
    exact isConnected_connectedComponentIn_iff.mpr hz
  · intro hS
    ext B
    constructor
    · rintro ⟨z,hz,hzB⟩
      exact hzB.symm.trans (hS.isPreconnected.connectedComponentIn hz)
    · intro he
      obtain ⟨z,hz⟩:=hS.nonempty
      exact ⟨z,hz,(hS.isPreconnected.connectedComponentIn hz).trans he.symm⟩

theorem connected_of_singleton_components {S B:Set ℂ} (he:components S={B}) : IsConnected S := by
  have hm:B∈components S := by rw [he];simp
  obtain ⟨z,hz,hzB⟩:=hm
  have hsub:B⊆S := hzB ▸ connectedComponentIn_subset S z
  have hsub':S⊆B := by
    intro w hw
    have hwC:connectedComponentIn S w∈components S := ⟨w,hw,rfl⟩
    rw [he] at hwC
    exact hwC ▸ mem_connectedComponentIn hw
  have hBS:B=S := Subset.antisymm hsub hsub'
  exact components_eq_singleton_iff.mp (hBS ▸ he)

theorem ncard_eq_one_iff {S:Set ℂ} : (components S).ncard=1 ↔ IsConnected S := by
  constructor
  · intro he
    obtain ⟨B,hB⟩:=Set.ncard_eq_one.mp he
    exact connected_of_singleton_components hB
  · intro hS
    rw [components_eq_singleton_iff.mpr hS]
    simp

end ArithmeticTopology.GenericComponentConnectedness
#print axioms ArithmeticTopology.GenericComponentConnectedness.components_eq_singleton_iff
#print axioms ArithmeticTopology.GenericComponentConnectedness.connected_of_singleton_components
#print axioms ArithmeticTopology.GenericComponentConnectedness.ncard_eq_one_iff
