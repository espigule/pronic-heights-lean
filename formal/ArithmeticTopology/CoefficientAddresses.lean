import ArithmeticTopology.RootSeries
import ArithmeticTopology.ActualAttractor

/-! Compact addresses for every consecutive integer coefficient alphabet. -/
noncomputable section
namespace ArithmeticTopology.CoefficientAddresses

abbrev Address (h : ℕ) := ℕ → Fin (2*h+1)
def coeff (h : ℕ) (i : Fin (2*h+1)) : ℤ := (i.val : ℤ)-(h : ℤ)
def digits (h : ℕ) (a : Address h) (n : ℕ) : ℤ := coeff h (a n)
def F (h : ℕ) (a : Address h) : ℂ → ℂ := RootSeries.integerDigitFunction (digits h a)
def SamePrefix {h : ℕ} (N : ℕ) (a b : Address h) : Prop := ∀ n, n<N → a n=b n

def zeroAddress (h : ℕ) : Address h := fun _ => ⟨h,by omega⟩

theorem coeff_bound (h : ℕ) (i : Fin (2*h+1)) : |coeff h i| ≤ (h : ℤ) := by
  unfold coeff
  have hi := i.isLt
  rw [abs_le]
  constructor <;> omega

theorem digits_bound (h : ℕ) (a : Address h) (n : ℕ) : |digits h a n| ≤ (h : ℤ) :=
  coeff_bound h (a n)

theorem zeroAddress_F (h : ℕ) (z : ℂ) : F h (zeroAddress h) z=1 := by
  simp [F,RootSeries.integerDigitFunction,digits,coeff,zeroAddress]

/-- Every actual bounded integer sequence has an address in the compact
finite-alphabet space; no coefficient sequences are lost. -/
theorem exists_address (h : ℕ) (d : ℕ → ℤ) (hd : ∀ n, |d n| ≤ (h : ℤ)) :
    ∃ a : Address h, digits h a=d := by
  have hb n := abs_le.mp (hd n)
  let a : Address h := fun n => ⟨(d n+(h:ℤ)).toNat,by
    have hh := hb n
    omega⟩
  refine ⟨a,?_⟩
  funext n
  dsimp [digits,coeff,a]
  have hh := hb n
  omega

end ArithmeticTopology.CoefficientAddresses
#print axioms ArithmeticTopology.CoefficientAddresses.coeff_bound
#print axioms ArithmeticTopology.CoefficientAddresses.digits_bound
#print axioms ArithmeticTopology.CoefficientAddresses.zeroAddress_F
#print axioms ArithmeticTopology.CoefficientAddresses.exists_address
