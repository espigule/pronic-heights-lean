import ArithmeticTopology.CoefficientAddresses

/-! Finite-prefix propagation through actual adjacent-coefficient bridges. -/
noncomputable section
namespace ArithmeticTopology.FinitePrefixConnectivity
open CoefficientAddresses

/-- If every adjacent pair of coefficients has a property-preserving bridge,
then removing the last specified coefficient preserves prefix invariance. -/
theorem drop_prefix {h : ℕ} (P : Address h → Prop) (m : ℕ)
    (hnext : ∀ a b, SamePrefix (m+1) a b → (P a ↔ P b))
    (hbridge : ∀ a : Address h, ∀ i : Fin (2*h),
      ∃ p q : Address h, SamePrefix m p a ∧ SamePrefix m q a ∧
        p m=i.castSucc ∧ q m=i.succ ∧ (P p ↔ P q)) :
    ∀ a b, SamePrefix m a b → (P a ↔ P b) := by
  classical
  intro a b hab
  have hpair (i : Fin (2*h)) :
      P (Function.update a m i.castSucc) ↔ P (Function.update a m i.succ) := by
    obtain ⟨p,q,hp,hq,hpm,hqm,hPQ⟩ := hbridge a i
    have hleft : SamePrefix (m+1) p (Function.update a m i.castSucc) := by
      intro n hn
      by_cases he : n=m
      · subst n; simpa using hpm
      · rw [Function.update_of_ne he]
        exact hp n (by omega)
    have hright : SamePrefix (m+1) q (Function.update a m i.succ) := by
      intro n hn
      by_cases he : n=m
      · subst n; simpa using hqm
      · rw [Function.update_of_ne he]
        exact hq n (by omega)
    exact (hnext _ _ hleft).symm.trans (hPQ.trans (hnext _ _ hright))
  have hall : ∀ i : Fin (2*h+1),
      P (Function.update a m i) ↔ P (Function.update a m 0) := by
    intro i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hpair i).symm.trans ih
  have hba : SamePrefix (m+1) b (Function.update a m (b m)) := by
    intro n hn
    by_cases he : n=m
    · subst n; simp
    · rw [Function.update_of_ne he]
      exact (hab n (by omega)).symm
  have haa : P a ↔ P (Function.update a m 0) := by
    simpa only [Function.update_eq_self] using hall (a m)
  exact haa.trans ((hall (b m)).symm.trans (hnext _ _ hba).symm)

/-- A property determined by a finite prefix and propagated across every
adjacent-coefficient bridge is constant on the complete address space. -/
theorem prefix_invariant_is_constant {h : ℕ} (P : Address h → Prop)
    (hbridge : ∀ m : ℕ, ∀ a : Address h, ∀ i : Fin (2*h),
      ∃ p q : Address h, SamePrefix m p a ∧ SamePrefix m q a ∧
        p m=i.castSucc ∧ q m=i.succ ∧ (P p ↔ P q))
    (N : ℕ) (hN : ∀ a b, SamePrefix N a b → (P a ↔ P b)) :
    ∀ a b, P a ↔ P b := by
  induction N with
  | zero => exact fun a b => hN a b (fun n hn => (Nat.not_lt_zero n hn).elim)
  | succ N ih => exact ih (drop_prefix P N hN (hbridge N))

end ArithmeticTopology.FinitePrefixConnectivity
#print axioms ArithmeticTopology.FinitePrefixConnectivity.drop_prefix
#print axioms ArithmeticTopology.FinitePrefixConnectivity.prefix_invariant_is_constant
