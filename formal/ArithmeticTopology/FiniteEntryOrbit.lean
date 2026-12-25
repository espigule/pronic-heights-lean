import ArithmeticTopology.TerminalBounds
import ArithmeticTopology.Continuation

/-! A finite actual entry preserves bounded integer-digit continuation. -/
noncomputable section
namespace ArithmeticTopology.FiniteEntryOrbit
open CentralWords TerminalBounds

def HasBoundedOrbit (x : ℝ) (s : ℝ × ℝ) : Prop :=
  ∃ B : ℝ, ∃ states : ℕ → ℝ × ℝ, ∃ digits : ℕ → ℤ,
    states 0 = s ∧ (∀ n, bounded B (states n)) ∧
    (∀ n, -6 ≤ digits n ∧ digits n ≤ 6) ∧
    ∀ n, states (n+1) = step x (states n) (digits n)

/-- Any finite admissible prefix can be placed before a bounded continuation.
Its finitely many states need no predetermined common bound. -/
theorem prepend (x : ℝ) (s : ℝ × ℝ) (ds : List ℤ)
    (hd : Admissible ds) (he : HasBoundedOrbit x (run x s ds)) :
    HasBoundedOrbit x s := by
  induction ds generalizing s with
  | nil => exact he
  | cons d ds ih =>
    have hdt : Admissible ds := fun e hm => hd e (by simp [hm])
    obtain ⟨B,states,digits,hzero,hbound,hadm,hstep⟩ := ih (step x s d) hdt he
    let C := max B (max |s.1| |s.2|)
    refine ⟨C,(fun n => Nat.casesOn n s states),
      (fun n => Nat.casesOn n d digits),rfl,?_,?_,?_⟩
    · intro n
      cases n with
      | zero =>
        exact ⟨(le_max_left _ _).trans (le_max_right _ _),
          (le_max_right _ _).trans (le_max_right _ _)⟩
      | succ n =>
        exact ⟨(hbound n).1.trans (le_max_left _ _),
          (hbound n).2.trans (le_max_left _ _)⟩
    · intro n
      cases n with
      | zero => exact hd d (by simp)
      | succ n => exact hadm n
    · intro n
      cases n with
      | zero => exact hzero
      | succ n => exact hstep n

/-- A bounded actual integer-digit orbit from (1,1) gives a complex double
zero with the same integer alphabet. -/
theorem complex_double_zero {x : ℝ} (hx : 1 < x)
    (ho : HasBoundedOrbit x (1,1)) :
    ∃ d : ℕ → ℤ, (∀ n, -6 ≤ d n ∧ d n ≤ 6) ∧
      Continuation.complexDigitFunction (fun n => (d n : ℝ)) (x⁻¹ : ℝ) = 0 ∧
      HasDerivAt (Continuation.complexDigitFunction (fun n => (d n : ℝ))) 0
        (x⁻¹ : ℝ) := by
  obtain ⟨B,states,digits,hzero,hbound,hadm,hstep⟩ := ho
  have hP (n : ℕ) : (states (n+1)).1 = x*(states n).1-(digits n : ℝ) :=
    congrArg Prod.fst (hstep n)
  have hV (n : ℕ) : (states (n+1)).2 = x*(states n).2+(states (n+1)).1 := by
    have hh := congrArg Prod.snd (hstep n)
    dsimp only [step] at hh
    rw [hP n]
    linarith
  have hd (n : ℕ) : |(digits n : ℝ)| ≤ 6 := by
    rw [abs_le]
    constructor
    · exact_mod_cast (hadm n).1
    · exact_mod_cast (hadm n).2
  refine ⟨digits,hadm,?_⟩
  apply Continuation.bounded_jet_complex_double_zero hx ⟨hP,hV⟩
    (fun n => (hbound n).1) (fun n => (hbound n).2) hd
  · exact congrArg Prod.fst hzero
  · exact congrArg Prod.snd hzero

end ArithmeticTopology.FiniteEntryOrbit
#print axioms ArithmeticTopology.FiniteEntryOrbit.prepend
#print axioms ArithmeticTopology.FiniteEntryOrbit.complex_double_zero
