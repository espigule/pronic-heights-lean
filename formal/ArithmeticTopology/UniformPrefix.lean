import ArithmeticTopology.CoefficientAddresses
import Mathlib.Topology.Compactness.Compact

/-! Compact clopen address predicates depend on one uniform finite prefix. -/
noncomputable section
open Set
namespace ArithmeticTopology.UniformPrefix
open CoefficientAddresses

def cylinder {h : ℕ} (N : ℕ) (a : Address h) : Set (Address h) :=
  {b | SamePrefix N a b}

private theorem cylinder_open {h : ℕ} (N : ℕ) (a : Address h) :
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

private theorem open_contains_cylinder {h : ℕ} {S : Set (Address h)}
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

/-- A compact open set of addresses has a uniform finite recognition depth.
This is topological compactness, with no decidability assumption on membership. -/
theorem compact_open_samePrefix {h : ℕ} {S : Set (Address h)}
    (hcompact : IsCompact S) (hopen : IsOpen S) :
    ∃ N : ℕ, ∀ a b : Address h, SamePrefix N a b → (a ∈ S ↔ b ∈ S) := by
  classical
  have hp (a : S) := open_contains_cylinder hopen a.property
  choose N hN using hp
  have hc : S ⊆ ⋃ a : S, cylinder (N a) a := by
    intro a ha
    refine mem_iUnion.mpr ⟨⟨a,ha⟩,?_⟩
    intro n _
    rfl
  obtain ⟨T,hT⟩ := hcompact.elim_finite_subcover (fun a : S => cylinder (N a) a)
    (fun a => cylinder_open (h := h) (N a) (a : Address h)) hc
  let depth := T.sup N
  have hforward (a b : Address h) (hab : SamePrefix depth a b) (ha : a ∈ S) : b ∈ S := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hT ha)
    obtain ⟨hit,hia⟩ := mem_iUnion.mp hi
    apply hN i
    intro n hn
    exact (hia n hn).trans (hab n (lt_of_lt_of_le hn (Finset.le_sup hit)))
  refine ⟨depth,fun a b hab => ⟨hforward a b hab,?_⟩⟩
  apply hforward b a
  intro n hn
  exact (hab n hn).symm

theorem clopen_samePrefix {h : ℕ} {S : Set (Address h)} (hS : IsClopen S) :
    ∃ N : ℕ, ∀ a b : Address h, SamePrefix N a b → (a ∈ S ↔ b ∈ S) :=
  compact_open_samePrefix hS.1.isCompact hS.2

end ArithmeticTopology.UniformPrefix
#print axioms ArithmeticTopology.UniformPrefix.compact_open_samePrefix
#print axioms ArithmeticTopology.UniformPrefix.clopen_samePrefix
