import ArithmeticTopology.HeightTwoPhaseDynamics
import Mathlib.Data.Real.Archimedean

noncomputable section
namespace ArithmeticTopology.HeightTwoPhaseScale
open HeightTwoPhaseDynamics

def phase (r x : ℝ) (m : ℕ) : ℝ := (r-x)*r^(3*m+3)

/-- An expanding geometric progression first reaches one fundamental band. -/
theorem first_scale {A k t : ℝ} (hk : 1<k) (ht : 0<t)
    (htop : t≤A*k) : ∃m:ℕ, A≤t*k^m ∧ t*k^m≤A*k := by
  by_cases hstart : A≤t
  · exact ⟨0,by simpa using hstart,by simpa using htop⟩
  have hratio : 1≤A/t := (le_div_iff₀ ht).mpr (by linarith)
  obtain ⟨n,hn,hn1⟩ := exists_nat_pow_near hratio hk
  have hlo : A<t*k^(n+1) := by
    have he := (div_lt_iff₀ ht).mp hn1
    simpa only [mul_comm] using he
  have hu : t*k^n≤A := by
    have he := (le_div_iff₀ ht).mp hn
    simpa only [mul_comm] using he
  refine ⟨n+1,le_of_lt hlo,?_⟩
  calc
    t*k^(n+1)=(t*k^n)*k := by rw [pow_succ]; ring
    _≤A*k := mul_le_mul_of_nonneg_right hu (by linarith)

theorem phase_identity {r x : ℝ} (hr : 0<r) (m : ℕ) :
    x=r-phase r x m/r^(3*m+3) := by
  dsimp [phase]
  field_simp [ne_of_gt hr]

theorem exists_entry_scale {A r x : ℝ} (hr : 1<r)
    (hx0 : r-A≤x) (hx1 : x<r) :
    ∃m:ℕ, A≤phase r x m ∧ phase r x m≤A*r^3 ∧
      x=r-phase r x m/r^(3*m+3) := by
  have hr0 : 0<r := by linarith
  have hk : 1<r^3 := one_lt_pow₀ hr (by decide)
  have ht : 0<(r-x)*r^3 := mul_pos (sub_pos.mpr hx1) (pow_pos hr0 _)
  have htop : (r-x)*r^3≤A*r^3 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨m,hlo,hhi⟩ := first_scale hk ht htop
  have he : (r-x)*r^3*(r^3)^m=phase r x m := by
    dsimp [phase]
    rw [←pow_mul,pow_add]
    ring
  exact ⟨m,he ▸ hlo,he ▸ hhi,phase_identity hr0 m⟩

end ArithmeticTopology.HeightTwoPhaseScale
