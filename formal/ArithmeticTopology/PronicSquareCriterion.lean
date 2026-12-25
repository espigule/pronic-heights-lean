import ArithmeticTopology.PronicCounting
import Mathlib.Algebra.Ring.Parity

/-! The exact odd-square reformulation of the positive pronic height condition. -/
namespace ArithmeticTopology.PronicSquareCriterion

theorem pronic_iff_odd_square {h : ℕ} (hh : 1 ≤ h) :
    (∃ q : ℕ, 2 ≤ q ∧ h = q*(q-1)) ↔
    ∃ m : ℕ, Odd m ∧ 4*h+1=m^2 := by
  constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨2*q-1,⟨q-1,by omega⟩,?_⟩
    have hs : q-1+1=q := Nat.sub_add_cancel (by omega)
    have ht : 2*q-1+1=2*q := Nat.sub_add_cancel (by omega)
    nlinarith
  · rintro ⟨m,⟨k,rfl⟩,he⟩
    refine ⟨k+1,?_,?_⟩
    · by_contra hn
      have : k=0 := by omega
      simp [this] at he
      omega
    · simp only [Nat.add_sub_cancel]
      nlinarith

end ArithmeticTopology.PronicSquareCriterion
#print axioms ArithmeticTopology.PronicSquareCriterion.pronic_iff_odd_square
