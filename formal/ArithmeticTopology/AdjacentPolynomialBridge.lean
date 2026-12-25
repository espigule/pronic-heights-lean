import ArithmeticTopology.CoefficientAddresses
import ArithmeticTopology.FinitePrefixConnectivity

/-! Exact polynomial bridges between consecutive integer coefficients. -/
noncomputable section
open Finset
namespace ArithmeticTopology.AdjacentPolynomialBridge
open CoefficientAddresses

private theorem finite_series (d : ℕ → ℤ) (N : ℕ) (hd : ∀ n, N≤n → d n=0) (z : ℂ) :
    RootSeries.integerDigitFunction d z=1-∑ n∈range N,(d n:ℂ)*z^(n+1) := by
  unfold RootSeries.integerDigitFunction
  rw [tsum_eq_sum (s := range N)]
  intro n hn
  simp only [mem_range,not_lt] at hn
  simp [hd n hn]

def leftDigits (d : ℕ → ℤ) (m n : ℕ) : ℤ := if n<m+1 then d n else 0
def rightDigits (d : ℕ → ℤ) (m n : ℕ) : ℤ :=
  if n<m+1 then d n+(if n=m then 1 else 0)
  else if n<2*(m+1) then -d (n-(m+1)) else 0

/-- The second admissible polynomial is exactly the first multiplied by
1-z^(m+1); all coefficients are reconstructed from the actual finite prefix. -/
theorem bridge_identity (d : ℕ → ℤ) (m : ℕ) (z : ℂ) :
    RootSeries.integerDigitFunction (rightDigits d m) z =
      (1-z^(m+1))*RootSeries.integerDigitFunction (leftDigits d m) z := by
  have hp : RootSeries.integerDigitFunction (leftDigits d m) z =
      1-∑n∈range (m+1),(d n:ℂ)*z^(n+1) := by
    rw [finite_series (leftDigits d m) (m+1) (by intro n hn; simp [leftDigits,not_lt.mpr hn])]
    congr 1
    apply sum_congr rfl
    intro n hn
    simp [leftDigits,mem_range.mp hn]
  have hq : RootSeries.integerDigitFunction (rightDigits d m) z =
      1-∑n∈range (2*(m+1)),(rightDigits d m n:ℂ)*z^(n+1) :=
    finite_series _ _ (by intro n hn; simp [rightDigits,show ¬n<m+1 by omega,not_lt.mpr hn]) z
  have hf : (∑n∈range (m+1),(rightDigits d m n:ℂ)*z^(n+1)) =
      (∑n∈range (m+1),(d n:ℂ)*z^(n+1))+z^(m+1) := by
    calc
      _ = ∑n∈range (m+1),((d n:ℂ)*z^(n+1)+(if n=m then z^(m+1) else 0)) := by
        apply sum_congr rfl
        intro n hn
        rw [rightDigits,if_pos (mem_range.mp hn)]
        by_cases he : n=m
        · simp [he]; ring
        · simp [he]
      _ = _ := by rw [sum_add_distrib]; simp
  have ht : (∑n∈range (m+1),(rightDigits d m (n+(m+1)):ℂ)*z^(n+(m+1)+1)) =
      -z^(m+1)*(∑n∈range (m+1),(d n:ℂ)*z^(n+1)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn' := mem_range.mp hn
    rw [rightDigits,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel]
    push_cast
    rw [show n+(m+1)+1=(m+1)+(n+1) by omega,pow_add]
    ring
  rw [hp,hq,show 2*(m+1)=(m+1)+(m+1) by omega,sum_range_add,hf]
  rw [show (∑x∈range (m+1),(rightDigits d m (m+1+x):ℂ)*z^(m+1+x+1)) =
      (∑x∈range (m+1),(rightDigits d m (x+(m+1)):ℂ)*z^(x+(m+1)+1)) by
    apply sum_congr rfl; intro x hx; rw [Nat.add_comm (m+1) x],ht]
  ring

private theorem coeff_injective (h : ℕ) : Function.Injective (coeff h) := by
  intro i j hij
  apply Fin.ext
  dsimp [coeff] at hij
  omega

/-- Every adjacent finite prefix has two actual bounded coefficient addresses
with exactly the same zeros in the open unit disk. -/
theorem adjacent_addresses (h m : ℕ) (a : Address h) (i : Fin (2*h)) :
    ∃ p q : Address h, SamePrefix m p a ∧ SamePrefix m q a ∧
      p m=i.castSucc ∧ q m=i.succ ∧
      ∀ z : ℂ, ‖z‖<1 → (F h p z=0 ↔ F h q z=0) := by
  let d := digits h (Function.update a m i.castSucc)
  have hd n : |d n|≤(h:ℤ) := digits_bound _ _ _
  have hdi : d m+1=coeff h i.succ := by simp [d,digits,coeff]; omega
  have hl n : |leftDigits d m n|≤(h:ℤ) := by
    unfold leftDigits
    split_ifs <;> simp_all
  have hr n : |rightDigits d m n|≤(h:ℤ) := by
    unfold rightDigits
    split_ifs with hn he hn2
    · rw [he,hdi]; exact coeff_bound h i.succ
    · simpa using hd n
    · simpa using hd (n-(m+1))
    · simp
  obtain ⟨p,hp⟩ := exists_address h (leftDigits d m) hl
  obtain ⟨q,hq⟩ := exists_address h (rightDigits d m) hr
  have hpe n : digits h p n=leftDigits d m n := congrFun hp n
  have hqe n : digits h q n=rightDigits d m n := congrFun hq n
  refine ⟨p,q,?_,?_,?_,?_,?_⟩
  · intro n hn
    apply coeff_injective h
    change digits h p n=digits h a n
    rw [hpe]
    simp [leftDigits,show n<m+1 by omega,d,digits,Function.update_of_ne (show n≠m by omega)]
  · intro n hn
    apply coeff_injective h
    change digits h q n=digits h a n
    rw [hqe]
    simp [rightDigits,show n<m+1 by omega,show n≠m by omega,d,digits]
  · apply coeff_injective h
    change digits h p m=coeff h i.castSucc
    rw [hpe]
    simp [leftDigits,d,digits]
  · apply coeff_injective h
    change digits h q m=coeff h i.succ
    rw [hqe]
    simpa [rightDigits] using hdi
  · intro z hz
    have he : F h q z=(1-z^(m+1))*F h p z := by
      simpa only [F,hp,hq] using bridge_identity d m z
    have hn : ‖z^(m+1)‖<1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz (by omega)
    have hne : (1:ℂ)-z^(m+1)≠0 := by
      intro hzero
      have heq : z^(m+1)=1 := (sub_eq_zero.mp hzero).symm
      rw [heq,norm_one] at hn
      exact (lt_irrefl 1) hn
    rw [he,mul_eq_zero]
    simp [hne]

/-- Uniform finite-prefix stability on a compact separated region forces
that region to contain no zero of any bounded coefficient series. -/
theorem no_roots_of_uniform_prefix {h : ℕ} {K : Set ℂ}
    (hK : ∀ z∈K, ‖z‖<1) (N : ℕ)
    (hN : ∀ a b : Address h, SamePrefix N a b →
      ((∃z∈K,F h a z=0) ↔ (∃z∈K,F h b z=0))) :
    ∀ a : Address h, ¬∃z∈K,F h a z=0 := by
  let P := fun a : Address h => ∃z∈K,F h a z=0
  have hb : ∀ m : ℕ, ∀ a : Address h, ∀ i : Fin (2*h),
      ∃p q : Address h, SamePrefix m p a ∧ SamePrefix m q a ∧
        p m=i.castSucc ∧ q m=i.succ ∧ (P p↔P q) := by
    intro m a i
    obtain ⟨p,q,hp,hq,hpi,hqi,he⟩ := adjacent_addresses h m a i
    refine ⟨p,q,hp,hq,hpi,hqi,?_⟩
    constructor <;> rintro ⟨z,hz,hzero⟩
    · exact ⟨z,hz,(he z (hK z hz)).mp hzero⟩
    · exact ⟨z,hz,(he z (hK z hz)).mpr hzero⟩
  intro a ha
  obtain ⟨z,hz,hzero⟩ := (FinitePrefixConnectivity.prefix_invariant_is_constant P hb N hN
    a (zeroAddress h)).mp ha
  exact one_ne_zero (by simpa only [zeroAddress_F] using hzero)

end ArithmeticTopology.AdjacentPolynomialBridge
#print axioms ArithmeticTopology.AdjacentPolynomialBridge.bridge_identity
#print axioms ArithmeticTopology.AdjacentPolynomialBridge.adjacent_addresses
#print axioms ArithmeticTopology.AdjacentPolynomialBridge.no_roots_of_uniform_prefix
