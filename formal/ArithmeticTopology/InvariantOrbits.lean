import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Real.Basic

/-!
# Infinite admissible orbits from invariant sets and variable finite returns

The theorems here do not postulate an orbit. They construct its states and digits
by classical choice from a one-step invariance hypothesis. The finite-return
version allows arbitrary positive return-word lengths; every intermediate state
is controlled by its explicit recursive certificate.
-/

namespace ArithmeticTopology
namespace InvariantOrbits

universe u v
variable {S : Type u} {D : Type v}

/-- One-step invariance produces an infinite admissible orbit. -/
theorem exists_orbit_of_invariant (F : D → S → S) (K : S → Prop)
    (hnext : ∀ s, K s → ∃ d, K (F d s)) (s₀ : S) (hs₀ : K s₀) :
    ∃ (states : ℕ → S) (digits : ℕ → D),
      states 0 = s₀ ∧ (∀ n, K (states n)) ∧
      ∀ n, states (n + 1) = F (digits n) (states n) := by
  classical
  let digit : {s // K s} → D := fun s => Classical.choose (hnext s.val s.property)
  have hdigit (s : {s // K s}) : K (F (digit s) s.val) :=
    Classical.choose_spec (hnext s.val s.property)
  let next : {s // K s} → {s // K s} := fun s => ⟨F (digit s) s.val, hdigit s⟩
  let orbit : ℕ → {s // K s} := Nat.rec ⟨s₀, hs₀⟩ (fun _ s => next s)
  refine ⟨fun n => (orbit n).val, fun n => digit (orbit n), rfl, ?_, ?_⟩
  · exact fun n => (orbit n).property
  · intro n
    rfl

/-- A finite controlled path terminating in the return set. `B` constrains each
intermediate state, while `Q` constrains the terminal state. -/
def BoundedReturn (F : D → S → S) (B Q : S → Prop) : List D → S → Prop
  | [], s => Q s
  | d :: ds, s => B s ∧ BoundedReturn F B Q ds (F d s)

/-- Execute a finite digit word in its displayed order. -/
def run (F : D → S → S) : List D → S → S
  | [], s => s
  | d :: ds, s => run F ds (F d s)

/-- The intermediate states of a finite word, including its start and
excluding its terminal state. -/
def intermediateStates (F : D → S → S) : List D → S → List S
  | [], _ => []
  | d :: ds, s => s :: intermediateStates F ds (F d s)

/-- The recursive return predicate is exactly a terminal-set test together
with a check of every explicitly computed intermediate state. -/
theorem boundedReturn_iff (F : D → S → S) (B Q : S → Prop)
    (ds : List D) (s : S) :
    BoundedReturn F B Q ds s ↔
      (∀ t ∈ intermediateStates F ds s, B t) ∧ Q (run F ds s) := by
  induction ds generalizing s with
  | nil => simp [BoundedReturn, intermediateStates, run]
  | cons d ds ih =>
      simp only [BoundedReturn, intermediateStates, run, List.mem_cons,
        forall_eq_or_imp, ih]
      exact and_assoc.symm

/-- Every controlled return path starts in the bounding set, including the
empty path, provided the return set is contained in that set. -/
theorem boundedReturn_start (F : D → S → S) (B Q : S → Prop)
    (hQB : ∀ s, Q s → B s) (ds : List D) (s : S)
    (h : BoundedReturn F B Q ds s) : B s := by
  cases ds with
  | nil => exact hQB s h
  | cons d ds => exact h.1

/-- The set of all controlled tails of return paths is invariant. The nonempty
return hypothesis is used only when the selected tail is empty. -/
theorem bounded_return_tails_invariant (F : D → S → S) (B Q : S → Prop)
    (hreturn : ∀ s, Q s → ∃ d ds, BoundedReturn F B Q (d :: ds) s) :
    ∀ s, (∃ ds, BoundedReturn F B Q ds s) →
      ∃ d, ∃ ds, BoundedReturn F B Q ds (F d s) := by
  intro s hs
  obtain ⟨ds, hds⟩ := hs
  cases ds with
  | nil =>
      obtain ⟨d, ds, hd⟩ := hreturn s hds
      exact ⟨d, ds, hd.2⟩
  | cons d ds => exact ⟨d, ds, hds.2⟩

/-- A controlled finite entry followed by variable positive finite returns
produces an infinite bounded admissible orbit from the entry's initial point. -/
theorem exists_orbit_of_bounded_entry_and_returns (F : D → S → S) (B Q : S → Prop)
    (hQB : ∀ s, Q s → B s)
    (hreturn : ∀ s, Q s → ∃ d ds, BoundedReturn F B Q (d :: ds) s)
    (s₀ : S) (hentry : ∃ ds, BoundedReturn F B Q ds s₀) :
    ∃ (states : ℕ → S) (digits : ℕ → D),
      states 0 = s₀ ∧ (∀ n, B (states n)) ∧
      ∀ n, states (n + 1) = F (digits n) (states n) := by
  let K : S → Prop := fun s => ∃ ds, BoundedReturn F B Q ds s
  have hK₀ : K s₀ := hentry
  have hKnext : ∀ s, K s → ∃ d, K (F d s) :=
    bounded_return_tails_invariant F B Q hreturn
  obtain ⟨states, digits, hzero, hstates, hstep⟩ :=
    exists_orbit_of_invariant F K hKnext s₀ hK₀
  refine ⟨states, digits, hzero, ?_, hstep⟩
  intro n
  obtain ⟨ds, hds⟩ := hstates n
  exact boundedReturn_start F B Q hQB ds (states n) hds

/-- Variable positive finite returns, with every intermediate state bounded,
produce an infinite bounded admissible orbit. No common return length is
assumed, and no bound on the collection of return lengths is required. -/
theorem exists_orbit_of_bounded_returns (F : D → S → S) (B Q : S → Prop)
    (hQB : ∀ s, Q s → B s)
    (hreturn : ∀ s, Q s → ∃ d ds, BoundedReturn F B Q (d :: ds) s)
    (s₀ : S) (hs₀ : Q s₀) :
    ∃ (states : ℕ → S) (digits : ℕ → D),
      states 0 = s₀ ∧ (∀ n, B (states n)) ∧
      ∀ n, states (n + 1) = F (digits n) (states n) :=
  exists_orbit_of_bounded_entry_and_returns F B Q hQB hreturn s₀ ⟨[], hs₀⟩

/-- The two-coordinate real recurrence used for the power-series value and
its logarithmic derivative. -/
def realStep (x d : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  (x * s.1 - d, x * s.2 + x * s.1 - d)

/-- The real recurrence with a finite controlled entry into the return set. -/
theorem exists_real_orbit_of_bounded_entry_and_returns (x : ℝ) (A : Set ℝ)
    (B Q : (ℝ × ℝ) → Prop)
    (hQB : ∀ s, Q s → B s)
    (hreturn : ∀ s, Q s → ∃ (d : A) (ds : List A),
      BoundedReturn (fun d : A => realStep x d.val) B Q (d :: ds) s)
    (s₀ : ℝ × ℝ)
    (hentry : ∃ ds, BoundedReturn (fun d : A => realStep x d.val) B Q ds s₀) :
    ∃ (states : ℕ → ℝ × ℝ) (digits : ℕ → ℝ),
      states 0 = s₀ ∧ (∀ n, B (states n)) ∧
      (∀ n, digits n ∈ A) ∧
      ∀ n, states (n + 1) = realStep x (digits n) (states n) := by
  obtain ⟨states, digits, hzero, hbound, hstep⟩ :=
    exists_orbit_of_bounded_entry_and_returns (fun d : A => realStep x d.val)
      B Q hQB hreturn s₀ hentry
  exact ⟨states, fun n => (digits n).val, hzero, hbound,
    fun n => (digits n).property, hstep⟩

/-- A digit alphabet is encoded by a subtype, so every produced digit is
admissible by construction. -/
theorem exists_real_orbit_of_bounded_returns (x : ℝ) (A : Set ℝ)
    (B Q : (ℝ × ℝ) → Prop)
    (hQB : ∀ s, Q s → B s)
    (hreturn : ∀ s, Q s → ∃ (d : A) (ds : List A),
      BoundedReturn (fun d : A => realStep x d.val) B Q (d :: ds) s)
    (s₀ : ℝ × ℝ) (hs₀ : Q s₀) :
    ∃ (states : ℕ → ℝ × ℝ) (digits : ℕ → ℝ),
      states 0 = s₀ ∧ (∀ n, B (states n)) ∧
      (∀ n, digits n ∈ A) ∧
      ∀ n, states (n + 1) = realStep x (digits n) (states n) := by
  obtain ⟨states, digits, hzero, hbound, hstep⟩ :=
    exists_orbit_of_bounded_returns (fun d : A => realStep x d.val)
      B Q hQB hreturn s₀ hs₀
  exact ⟨states, fun n => (digits n).val, hzero, hbound,
    fun n => (digits n).property, hstep⟩

#print axioms ArithmeticTopology.InvariantOrbits.exists_orbit_of_invariant
#print axioms ArithmeticTopology.InvariantOrbits.boundedReturn_iff
#print axioms ArithmeticTopology.InvariantOrbits.boundedReturn_start
#print axioms ArithmeticTopology.InvariantOrbits.bounded_return_tails_invariant
#print axioms ArithmeticTopology.InvariantOrbits.exists_orbit_of_bounded_entry_and_returns
#print axioms ArithmeticTopology.InvariantOrbits.exists_orbit_of_bounded_returns
#print axioms ArithmeticTopology.InvariantOrbits.exists_real_orbit_of_bounded_entry_and_returns
#print axioms ArithmeticTopology.InvariantOrbits.exists_real_orbit_of_bounded_returns

end InvariantOrbits
end ArithmeticTopology
