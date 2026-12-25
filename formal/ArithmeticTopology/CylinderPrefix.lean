import ArithmeticTopology.UniformPrefix
import ArithmeticTopology.AdjacentPolynomialBridge

/-! Relative finite-prefix propagation inside a fixed coefficient cylinder. -/
noncomputable section
open Set
namespace ArithmeticTopology.CylinderPrefix
open CoefficientAddresses UniformPrefix

theorem cylinder_isOpen {h : ℕ} (N : ℕ) (a : Address h) :
    IsOpen (cylinder N a) := by
  have he : cylinder N a = ⋂ n ∈ Finset.range N, {b : Address h | b n=a n} := by
    ext b
    simp only [cylinder,SamePrefix,mem_setOf_eq,mem_iInter,Finset.mem_range]
    exact forall_congr' fun n => forall_congr' fun _ => eq_comm
  rw [he]
  apply (Finset.finite_toSet (Finset.range N)).isOpen_biInter
  intro n _
  exact (isOpen_discrete ({a n} : Set (Fin (2*h+1)))).preimage
    (continuous_apply n : Continuous (fun b : Address h => b n))

theorem cylinder_isClosed {h : ℕ} (N : ℕ) (a : Address h) :
    IsClosed (cylinder N a) := by
  have he : cylinder N a = ⋂ n ∈ Finset.range N, {b : Address h | b n=a n} := by
    ext b
    simp only [cylinder,SamePrefix,mem_setOf_eq,mem_iInter,Finset.mem_range]
    exact forall_congr' fun n => forall_congr' fun _ => eq_comm
  rw [he]
  exact isClosed_biInter fun n _ => isClosed_singleton.preimage (continuous_apply n)

theorem open_contains_cylinder {h : ℕ} {S : Set (Address h)}
    (hS : IsOpen S) {a : Address h} (ha : a ∈ S) :
    ∃ N : ℕ, cylinder N a ⊆ S := by
  obtain ⟨I,U,hU,hsub⟩ := isOpen_pi_iff.mp hS a ha
  refine ⟨I.sup id+1,?_⟩
  intro b hb
  apply hsub
  intro n hn
  have hnN : n < I.sup id+1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  rw [←hb n hnN]
  exact (hU n hn).2

/-- Property-preserving bridges after a fixed prefix make every clopen
property constant on that prefix cylinder. -/
theorem invariant_on_cylinder {h : ℕ} (N : ℕ) (P : Address h → Prop)
    (hP : IsClopen {a | P a})
    (hbridge : ∀ m, N≤m → ∀ a : Address h, ∀ i : Fin (2*h),
      ∃p q : Address h, SamePrefix m p a ∧ SamePrefix m q a ∧
        p m=i.castSucc ∧ q m=i.succ ∧ (P p ↔ P q)) :
    ∀ a b, SamePrefix N a b → (P a ↔ P b) := by
  obtain ⟨M,hM⟩ := clopen_samePrefix hP
  have hdown (k : ℕ) :
      (∀ a b, SamePrefix (N+k) a b → (P a ↔ P b)) →
      ∀ a b, SamePrefix N a b → (P a ↔ P b) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      apply ih
      apply FinitePrefixConnectivity.drop_prefix P (N+k)
      · simpa only [Nat.add_succ] using hk
      · exact hbridge (N+k) (Nat.le_add_right N k)
  apply hdown M
  intro a b hab
  exact hM a b (fun n hn => hab n (by omega))

/-- Root existence in a compact isolated region is constant throughout a
fixed cylinder once its restricted predicate is clopen. -/
theorem root_predicate_on_cylinder {h : ℕ} {K : Set ℂ}
    (hK : ∀ z∈K, ‖z‖<1) (N : ℕ) (a : Address h)
    (hP : IsClopen {b : Address h | b∈cylinder N a ∧ ∃z∈K,F h b z=0}) :
    ∀ b∈cylinder N a,
      ((∃z∈K,F h b z=0) ↔ (∃z∈K,F h a z=0)) := by
  let P := fun b : Address h => b∈cylinder N a ∧ ∃z∈K,F h b z=0
  have hb : ∀ m, N≤m → ∀ b : Address h, ∀ i : Fin (2*h),
      ∃p q : Address h, SamePrefix m p b ∧ SamePrefix m q b ∧
        p m=i.castSucc ∧ q m=i.succ ∧ (P p ↔ P q) := by
    intro m hm b i
    obtain ⟨p,q,hp,hq,hpi,hqi,he⟩ := AdjacentPolynomialBridge.adjacent_addresses h m b i
    have hpq : p∈cylinder N a ↔ q∈cylinder N a := by
      constructor <;> intro ht n hn
      · exact (ht n hn).trans ((hp n (lt_of_lt_of_le hn hm)).trans
          (hq n (lt_of_lt_of_le hn hm)).symm)
      · exact (ht n hn).trans ((hq n (lt_of_lt_of_le hn hm)).trans
          (hp n (lt_of_lt_of_le hn hm)).symm)
    refine ⟨p,q,hp,hq,hpi,hqi,?_⟩
    constructor <;> rintro ⟨hc,z,hz,hf⟩
    · exact ⟨hpq.mp hc,z,hz,(he z (hK z hz)).mp hf⟩
    · exact ⟨hpq.mpr hc,z,hz,(he z (hK z hz)).mpr hf⟩
  intro b hbc
  have haa : a∈cylinder N a := fun _ _ => rfl
  have he := invariant_on_cylinder N P hP hb a b hbc
  simpa only [P,hbc,haa,true_and] using he.symm

end ArithmeticTopology.CylinderPrefix
#print axioms ArithmeticTopology.CylinderPrefix.cylinder_isOpen
#print axioms ArithmeticTopology.CylinderPrefix.cylinder_isClosed
#print axioms ArithmeticTopology.CylinderPrefix.open_contains_cylinder
#print axioms ArithmeticTopology.CylinderPrefix.invariant_on_cylinder
#print axioms ArithmeticTopology.CylinderPrefix.root_predicate_on_cylinder
