import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ArithmeticTopology.HeightTwoEntryLowerBound

noncomputable section
namespace ArithmeticTopology.LogarithmicEntryAsymptotic

/-- Elementary quantitative form of the log-log error estimate. -/
theorem envelope {a b c : ℝ} (ha : 0<a) :
    ∃C:ℝ, 0<C ∧ ∀k L:ℝ, 0<k→1≤L→
      k≤L/a+b→L-2*Real.log k-c≤k*a→
      |k-L/a|≤C*(1+Real.log L) := by
  let M := 1/a+|b|+1
  have hM : 1≤M := by dsimp [M]; linarith [abs_nonneg b,show 0<1/a by positivity]
  have hM0 : 0<M := by linarith
  have hlogM : 0≤Real.log M := Real.log_nonneg hM
  let D := 2+2*Real.log M+|c|
  have hD : 2≤D := by dsimp [D]; linarith [abs_nonneg c]
  let C := |b|+D/a
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro k L hk hL hupper hlower
  have hL0 : 0<L := by linarith
  have hlogL : 0≤Real.log L := Real.log_nonneg hL
  have hkb : k≤L/a+|b| := hupper.trans (add_le_add_left (le_abs_self b) _)
  have hkm : k≤M*L := by
    have hbL : |b|≤|b| *L := by nlinarith [abs_nonneg b]
    have he : M*L=L/a+|b| *L+L := by dsimp [M]; ring
    rw [he]
    linarith
  have hlogk : Real.log k≤Real.log M+Real.log L := by
    have hh := Real.log_le_log hk hkm
    rwa [Real.log_mul hM0.ne' hL0.ne'] at hh
  have haC : a*C=a*|b|+D := by dsimp [C]; field_simp; ring
  have hCge : |b|≤C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hCa : D≤a*C := by rw [haC]; exact le_add_of_nonneg_left (by positivity)
  have hupper' : k-L/a≤C*(1+Real.log L) := by
    have hc0 : C≤C*(1+Real.log L) := by nlinarith
    exact (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hkb)).trans (hCge.trans hc0)
  have hlower' : -C*(1+Real.log L)≤k-L/a := by
    have hcl : c≤|c| := le_abs_self c
    have hm : D-2+2*Real.log L≤D*(1+Real.log L) := by
      nlinarith [mul_nonneg (show 0≤D-2 by linarith) hlogL]
    have hmul : D*(1+Real.log L)≤(a*C)*(1+Real.log L) :=
      mul_le_mul_of_nonneg_right hCa (by linarith)
    have hd : D-2=2*Real.log M+|c| := by dsimp [D]; ring
    rw [hd] at hm
    have hlow : L-k*a≤a*C*(1+Real.log L) := by linarith
    apply (mul_le_mul_left ha).mp
    have he : a*(k-L/a)=k*a-L := by field_simp
    rw [he]
    nlinarith only [hlow]
  exact abs_le.mpr ⟨by simpa only [neg_mul] using hlower',hupper'⟩

end ArithmeticTopology.LogarithmicEntryAsymptotic
#print axioms ArithmeticTopology.LogarithmicEntryAsymptotic.envelope
