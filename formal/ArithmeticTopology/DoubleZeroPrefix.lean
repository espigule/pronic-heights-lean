import ArithmeticTopology.DoubleZeroOrbit
import ArithmeticTopology.CorePrefixExclusion

noncomputable section
namespace ArithmeticTopology.DoubleZeroPrefix
open CorePrefixExclusion FinitePrefixExclusion

/-- Every genuine real double-zero series survives every finite support
escape test, including at isolated real double zeros. -/
theorem not_escapes {h : ℕ} {x : ℝ} (hx : 1<x) {d : ℕ→ℤ}
    (hd : ∀n, |d n|≤(h:ℤ))
    (hv : HasSum (fun n:ℕ=>(d n:ℝ)*(x⁻¹)^(n+1)) 1)
    (hw : HasSum (fun n:ℕ=>(n+1:ℝ)*(d n:ℝ)*(x⁻¹)^(n+1)) 0)
    (N : ℕ) : ¬Escapes h (x:ℂ) N (2*x,1) := by
  obtain ⟨s,hs,hb,ht⟩ := DoubleZeroOrbit.exists_bounded_orbit hx hd hv hw
  let t : ℕ→ℝ×ℝ := fun n=>(x*((s n).1+(s n).2),(s n).2)
  have hR : 0<(x-1)^2 := sq_pos_of_pos (by linarith)
  have hdR n : |(d n:ℝ)|≤(h:ℝ) := by exact_mod_cast hd n
  have hstep n : t (n+1)=SupportCoordinateBounds.step (x:ℂ) (d n) (t n) := by
    dsimp [t,SupportCoordinateBounds.step]
    rw [ht n]
    apply Prod.ext <;> dsimp [CentralWords.step] <;> ring
  have hno n : ¬Exit h (x:ℂ) (t n) := by
    have hbV : |(t n).2| *(x-1)^2≤(h:ℝ) := (le_div_iff₀ hR).mp (hb n).2
    have he : (t n).1=(s (n+1)).2+(d n:ℝ) := by
      rw [ht n]
      dsimp [t,CentralWords.step]
      ring
    have hbS : |(t n).1|≤(h:ℝ)/(x-1)^2+(h:ℝ) := by
      rw [he]
      exact (abs_add _ _).trans (add_le_add (hb (n+1)).2 (hdR n))
    have hscaled : |(t n).1| *(x-1)^2≤(h:ℝ)*((x-1)^2+1) := by
      have heq : (h:ℝ)/(x-1)^2+(h:ℝ)=((h:ℝ)*((x-1)^2+1))/(x-1)^2 := by field_simp; ring
      rw [heq] at hbS
      exact (le_div_iff₀ hR).mp hbS
    rintro (he|he)
    · exact not_lt_of_ge hbV (by simpa [Exit,Complex.ofReal_re] using he)
    · exact not_lt_of_ge hscaled (by simpa [Exit,Complex.ofReal_re] using he)
  have hn : ∀k n, ¬Escapes h (x:ℂ) k (t n) := by
    intro k
    induction k with
    | zero => exact hno
    | succ k ih =>
      intro n he
      rcases he with he|he
      · exact hno n he
      · have had := he (⟨d n,abs_le.mp (hd n)⟩ : Digit h)
        rw [←hstep n] at had
        exact ih (n+1) had
  have hz : t 0=(2*x,1) := by simp [t,hs]; ring
  simpa only [hz] using hn N 0
end ArithmeticTopology.DoubleZeroPrefix
#print axioms ArithmeticTopology.DoubleZeroPrefix.not_escapes
