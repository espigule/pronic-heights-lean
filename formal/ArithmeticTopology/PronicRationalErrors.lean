import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Rational parts of the actual outer-return errors. -/
noncomputable section
namespace ArithmeticTopology.PronicRationalErrors

private theorem reciprocal_bounds {a r b : ℝ} (hr : 0<r) (hra : r≤a)
    (hb0 : 0≤b) (hb : b≤a^2) :
    0≤b/r^2-b/a^2 ∧ b/r^2-b/a^2≤2*a*(a-r)/r^2 ∧
    0≤b/r-b/a ∧ b/r-b/a≤a*(a-r)/r := by
  have ha : 0<a := lt_of_lt_of_le hr hra
  have hd : 0≤a-r := sub_nonneg.mpr hra
  have hs : a+r≤2*a := by linarith
  have hs0 : 0≤a+r := by linarith
  have es : b/r^2-b/a^2=b*(a-r)*(a+r)/(r^2*a^2) := by field_simp; ring
  have el : b/r-b/a=b*(a-r)/(r*a) := by field_simp; ring
  rw [es,el]
  refine ⟨by positivity,?_,by positivity,?_⟩
  · calc
      _ ≤ a^2*(a-r)*(2*a)/(r^2*a^2) := by gcongr
      _ = 2*a*(a-r)/r^2 := by field_simp; ring
  · calc
      _ ≤ a^2*(a-r)/(r*a) := by gcongr
      _ = a*(a-r)/r := by field_simp; ring

/-- Both signs of the variable layer have the same explicit rational
error bound; the state formulas are the actual q-limit traces. -/
theorem rational_trace_errors {q x z Z : ℝ} (hq : 2≤q)
    (hx : 1<x) (hxq : x≤q) (hz0 : 0≤z) (hz : z≤Z) :
    |(q-1)*(q-2)/(x-1)^2-1+z/(x-1)-(z-1)/(q-1)|≤
      (q-x)*(2*(q-1)/(x-1)^2+Z/((q-1)*(x-1))) ∧
    |(2-x)*(q-1)*(q-2)/(x-1)^2-2+z/(x-1)-
      (z-((q-1)^2+1))/(q-1)|≤
      (q-x)*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+Z/((q-1)*(x-1))) ∧
    |(q-1)*(q-2)/(x-1)^2-z/(x-1)-(q-2-z)/(q-1)|≤
      (q-x)*(2*(q-1)/(x-1)^2+Z/((q-1)*(x-1))) ∧
    |(2-x)*(q-1)*(q-2)/(x-1)^2-z/(x-1)+((q-2)^2+z)/(q-1)|≤
      (q-x)*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+Z/((q-1)*(x-1))) := by
  let b := (q-1)*(q-2)
  let d := b/(x-1)^2-b/(q-1)^2
  let e := b/(x-1)-b/(q-1)
  let f := z*(q-x)/((q-1)*(x-1))
  have hr : 0<x-1 := by linarith
  have ha : 0<q-1 := by linarith
  have hδ : 0≤q-x := sub_nonneg.mpr hxq
  have hb0 : 0≤b := by dsimp [b]; exact mul_nonneg ha.le (by linarith)
  have hb : b≤(q-1)^2 := by dsimp [b]; nlinarith
  obtain ⟨hd0,hd,he0,he⟩ := reciprocal_bounds hr
    (show x-1≤q-1 by linarith) hb0 hb
  change 0≤d at hd0
  change 0≤e at he0
  have hd' : d≤2*(q-1)*(q-x)/(x-1)^2 := by simpa [d] using hd
  have he' : e≤(q-1)*(q-x)/(x-1) := by simpa [e] using he
  have hf0 : 0≤f := by dsimp [f]; positivity
  have hf : f≤Z*(q-x)/((q-1)*(x-1)) := by dsimp [f]; gcongr
  have hV : d+f≤(q-x)*(2*(q-1)/(x-1)^2+Z/((q-1)*(x-1))) := by
    calc
      d+f≤2*(q-1)*(q-x)/(x-1)^2+Z*(q-x)/((q-1)*(x-1)) := add_le_add hd' hf
      _ = _ := by ring
  have hS : d+e+f≤(q-x)*(2*(q-1)/(x-1)^2+(q-1)/(x-1)+Z/((q-1)*(x-1))) := by
    calc
      d+e+f≤2*(q-1)*(q-x)/(x-1)^2+(q-1)*(q-x)/(x-1)+Z*(q-x)/((q-1)*(x-1)) := add_le_add (add_le_add hd' he') hf
      _ = _ := by ring
  have idWV : b/(x-1)^2-1+z/(x-1)-(z-1)/(q-1)=d+f := by
    dsimp [b,d,f]; field_simp; ring
  have idWS : (2-x)*b/(x-1)^2-2+z/(x-1)-(z-((q-1)^2+1))/(q-1)=d-e+f := by
    dsimp [b,d,e,f]; field_simp; ring
  have idUV : b/(x-1)^2-z/(x-1)-(q-2-z)/(q-1)=d-f := by
    dsimp [b,d,f]; field_simp; ring
  have idUS : (2-x)*b/(x-1)^2-z/(x-1)+((q-2)^2+z)/(q-1)=d-e-f := by
    dsimp [b,d,e,f]; field_simp; ring
  rw [show (2-x)*(q-1)*(q-2)=(2-x)*b by dsimp [b]; ring]
  change |b/(x-1)^2-1+z/(x-1)-(z-1)/(q-1)|≤_ ∧
    |(2-x)*b/(x-1)^2-2+z/(x-1)-(z-((q-1)^2+1))/(q-1)|≤_ ∧
    |b/(x-1)^2-z/(x-1)-(q-2-z)/(q-1)|≤_ ∧
    |(2-x)*b/(x-1)^2-z/(x-1)+((q-2)^2+z)/(q-1)|≤_
  rw [idWV,idWS,idUV,idUS]
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_of_nonneg (add_nonneg hd0 hf0)]
    exact hV
  · calc
      |d-e+f|≤|d-e|+|f| := abs_add _ _
      _ ≤ |d|+|e|+|f| := add_le_add_right (abs_sub d e) _
      _ = d+e+f := by rw [abs_of_nonneg hd0,abs_of_nonneg he0,abs_of_nonneg hf0]
      _ ≤ _ := hS
  · calc
      |d-f|≤|d|+|f| := abs_sub _ _
      _ = d+f := by rw [abs_of_nonneg hd0,abs_of_nonneg hf0]
      _ ≤ _ := hV
  · calc
      |d-e-f|≤|d-e|+|f| := abs_sub _ _
      _ ≤ |d|+|e|+|f| := add_le_add_right (abs_sub d e) _
      _ = d+e+f := by rw [abs_of_nonneg hd0,abs_of_nonneg he0,abs_of_nonneg hf0]
      _ ≤ _ := hS

end ArithmeticTopology.PronicRationalErrors
#print axioms ArithmeticTopology.PronicRationalErrors.rational_trace_errors
