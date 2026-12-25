import ArithmeticTopology.HeightSixGridGeometry

/-! A centrally reflected source table needs only its nonnegative columns
checked.  Both digits and the complete closed buffers are reflected. -/
noncomputable section
namespace ArithmeticTopology.HeightSixGridReflection
open HeightSixJetPerturbation

def flip (s : ℝ × ℝ) : ℝ × ℝ := (-s.1, -s.2)

@[simp] theorem flip_flip (s : ℝ × ℝ) : flip (flip s) = s := by
  ext <;> simp [flip]

theorem realStep_flip (x : ℝ) (d : ℤ) (s : ℝ × ℝ) :
    InvariantOrbits.realStep x ((-d : ℤ) : ℝ) (flip s) =
      flip (InvariantOrbits.realStep x (d : ℝ) s) := by
  ext <;> simp [flip, InvariantOrbits.realStep] <;> ring

theorem close_flip {e : ℝ} {s t : ℝ × ℝ} :
    close e (flip s) (flip t) ↔ close e s t := by
  have h (a b : ℝ) : |-a - -b| = |a-b| := by
    rw [show -a - -b = -(a-b) by ring, abs_neg]
  simp only [close,flip,h]

/-- Reflection completes the actual one-step buffered return certificate.
The input is only its nonnegative horizontal half; no return for the other
half is assumed. -/
theorem full_return_of_nonnegative {x η : ℝ} {K : Set (ℝ × ℝ)}
    (hsym : ∀ s : ℝ × ℝ, s ∈ K ↔ flip s ∈ K)
    (hhalf : ∀ s ∈ K, 0 ≤ s.1 → ∃ d : ℤ, |d| ≤ 6 ∧
      ∀ t : ℝ × ℝ, close η t (InvariantOrbits.realStep x (d : ℝ) s) → t ∈ K) :
    ∀ s ∈ K, ∃ d : ℤ, |d| ≤ 6 ∧
      ∀ t : ℝ × ℝ, close η t (InvariantOrbits.realStep x (d : ℝ) s) → t ∈ K := by
  intro s hs
  by_cases hp : 0 ≤ s.1
  · exact hhalf s hs hp
  · obtain ⟨d,hd,hret⟩ := hhalf (flip s) ((hsym s).mp hs) (by
      dsimp [flip]
      linarith)
    refine ⟨-d, by simpa using hd, ?_⟩
    intro t ht
    apply (hsym t).mpr
    apply hret (flip t)
    have hstep : InvariantOrbits.realStep x (d : ℝ) (flip s) =
        flip (InvariantOrbits.realStep x ((-d : ℤ) : ℝ) s) := by
      simpa using realStep_flip x (-d) s
    rw [hstep]
    exact close_flip.mpr ht

/-- Reflection on integer-indexed closed grid rectangles is exact. -/
theorem cell_reflection (N : ℝ) (i l u : ℤ) (s : ℝ × ℝ) :
    ((i : ℝ) ≤ N*s.1 ∧ N*s.1 ≤ (i : ℝ)+1 ∧
      (l : ℝ) ≤ N*s.2 ∧ N*s.2 ≤ (u : ℝ)+1) ↔
    (((-i-1 : ℤ) : ℝ) ≤ N*(flip s).1 ∧ N*(flip s).1 ≤ ((-i-1 : ℤ) : ℝ)+1 ∧
      ((-u-1 : ℤ) : ℝ) ≤ N*(flip s).2 ∧ N*(flip s).2 ≤ ((-l-1 : ℤ) : ℝ)+1) := by
  simp only [Int.cast_sub, Int.cast_neg, Int.cast_one,flip]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;>
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end ArithmeticTopology.HeightSixGridReflection
#print axioms ArithmeticTopology.HeightSixGridReflection.flip_flip
#print axioms ArithmeticTopology.HeightSixGridReflection.realStep_flip
#print axioms ArithmeticTopology.HeightSixGridReflection.close_flip
#print axioms ArithmeticTopology.HeightSixGridReflection.full_return_of_nonnegative
#print axioms ArithmeticTopology.HeightSixGridReflection.cell_reflection
