import ArithmeticTopology.PronicOuterWords
import ArithmeticTopology.PronicOuterCorrections
import ArithmeticTopology.PronicRationalErrors

/-! Uniform error estimates for the actual admissible outer return words. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicOuterErrorBounds
open CentralWords PronicParabolicWords PronicPhaseNormalization PronicOuterWords
open PronicOuterCorrections PronicRationalErrors PronicEnvelopeBounds

def leftWord (q : ℤ) (m : ℕ) : ℕ → List ℤ
  | 0 => A q m
  | j+1 => W q m j

theorem leftWord_admissible {q : ℤ} (hq : 3≤q) (m j : ℕ) :
    ∀d∈leftWord q m j,|d|≤h q := by
  cases j with
  | zero => exact A_admissible hq m
  | succ j => exact W_admissible hq m j

/-- A single natural index describes every genuine variable left word. -/
theorem leftWord_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m j : ℕ) (hm : 2≤m) :
    let s := leftPhase q x m
    let z := x^(j+1)*s
    (run x (1,1) (leftWord q m j)).2=(b q:ℝ)/(x-1)^2-1+z/(x-1)+
      ((q:ℝ)-x)*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-1-((m:ℝ)+j-1)*s)/(x-1)) ∧
    (run x (1,1) (leftWord q m j)).1+(run x (1,1) (leftWord q m j)).2=
      (2-x)*(b q:ℝ)/(x-1)^2-2+z/(x-1)+
      ((q:ℝ)-x)*x^j/2*((1+s)/(x-1)^2+((m:ℝ)-j-2-((m:ℝ)+j)*s)/(x-1)) := by
  cases j with
  | zero =>
    obtain ⟨hV,hS⟩ := A_trace q x hx m (by omega)
    dsimp only [leftWord]
    constructor <;> first | rw [hS] | rw [hV]
    all_goals simp only [Nat.cast_zero,pow_zero,pow_one]; ring
  | succ j =>
    obtain ⟨hV,hS⟩ := W_trace q x hx m j hm
    dsimp only [leftWord]
    constructor <;> first | rw [hS] | rw [hV]
    all_goals simp only [Nat.cast_succ,pow_succ]; ring

private theorem small_displacement {q x δ : ℝ} {m : ℕ} (hq : 8≤q)
    (hx : q-1/2≤x) (hd0 : 0≤δ) (hs : δ*x^(m-1)≤1/2) :
    δ≤1/(2*(q-1/2)^(m-1)) := by
  have hρ : 0<q-1/2 := by linarith
  have hpow : (q-1/2)^(m-1)≤x^(m-1) := pow_le_pow_left₀ hρ.le hx _
  apply (le_div_iff₀ (by positivity : 0<2*(q-1/2)^(m-1))).mpr
  have hm := mul_le_mul_of_nonneg_left hpow hd0
  nlinarith

private theorem abs_trace_split (a c l : ℝ) : |a+c-l|≤|a-l|+|c| := by
  convert abs_add (a-l) c using 1; congr 1; ring

/-- The actual left word is within 1/(5q) of both limiting traces. -/
theorem left_trace_error {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 4≤m) (hj : j+2≤m)
    (hs : 0≤leftPhase q x m) (hz : x^(j+1)*leftPhase q x m≤q) :
    let z := x^(j+1)*leftPhase q x m
    |(run x (1,1) (leftWord q m j)).2-(z-1)/((q:ℝ)-1)|<1/(5*(q:ℝ)) ∧
    |(run x (1,1) (leftWord q m j)).1+(run x (1,1) (leftWord q m j)).2-
      (z-(((q:ℝ)-1)^2+1))/((q:ℝ)-1)|<1/(5*(q:ℝ)) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  have hx2 : 2≤x := by linarith
  have hx1 : 1<x := by linarith
  have hδ : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hz0 : 0≤x^(j+1)*leftPhase q x m := mul_nonneg (by positivity) hs
  have hphase : leftPhase q x m=1-2*((q:ℝ)-x)*x^(m-1) := by
    dsimp [leftPhase,phase]; ring
  have hsmall : ((q:ℝ)-x)*x^(m-1)≤1/2 := by rw [hphase] at hs; linarith
  have hD := small_displacement hqR hx hδ hsmall
  obtain ⟨cV,cS⟩ := left_corrections hx2 hj hδ hs hphase hz
  obtain ⟨rV,rS,_,_⟩ := rational_trace_errors (by linarith : (2:ℝ)≤q) hx1 hxq hz0 hz
  obtain ⟨eV,eS,_,_⟩ := envelopes_lt hqR hx hm hδ hD
  obtain ⟨wV,wS⟩ := leftWord_trace q x (by linarith) m j (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  dsimp only
  constructor
  · rw [wV,hb]
    calc
      _ ≤ _ := abs_trace_split _ _ _
      _ ≤ _ := add_le_add rV cV
      _ = ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+(q:ℝ)/(((q:ℝ)-1)*(x-1)))+
        1/(4*x)*(1/(x-1)^2+1/(x-1))+
        ((q:ℝ)-x)*(q:ℝ)/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1)) := by ring
      _ < _ := eV
  · rw [wS,hb]
    have rS' : |(2-x)*(((q:ℝ)-1)*((q:ℝ)-2))/(x-1)^2-2+
        x^(j+1)*leftPhase q x m/(x-1)-
        (x^(j+1)*leftPhase q x m-(((q:ℝ)-1)^2+1))/((q:ℝ)-1)|≤
        ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+((q:ℝ)-1)/(x-1)+
          (q:ℝ)/(((q:ℝ)-1)*(x-1))) := by simpa only [mul_assoc] using rS
    calc
      _ ≤ _ := abs_trace_split _ _ _
      _ ≤ _ := add_le_add rS' cS
      _ = ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+((q:ℝ)-1)/(x-1)+(q:ℝ)/(((q:ℝ)-1)*(x-1)))+
        (1/4)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
        ((q:ℝ)-x)*(q:ℝ)/(2*x)*(1/(x-1)^2+2*(m:ℝ)/(x-1)) := by ring
      _ < _ := eS

/-- The actual right word is within 1/(5q) of both limiting traces. -/
theorem right_trace_error {q : ℤ} {x : ℝ} {m j : ℕ} (hq : 8≤q)
    (hx : (q:ℝ)-1/2≤x) (hxq : x≤q) (hm : 4≤m) (hj : j+1≤m)
    (hs : 0≤leftPhase q x m) (ht : 0≤rightPhase q x m)
    (hz : x^(j+1)*rightPhase q x m≤2*(q:ℝ)) :
    let z := x^(j+1)*rightPhase q x m
    |(run x (1,1) (U q (m+1) j)).2-((q:ℝ)-2-z)/((q:ℝ)-1)|<1/(5*(q:ℝ)) ∧
    |(run x (1,1) (U q (m+1) j)).1+(run x (1,1) (U q (m+1) j)).2+
      (((q:ℝ)-2)^2+z)/((q:ℝ)-1)|<1/(5*(q:ℝ)) := by
  have hqR : (8:ℝ)≤q := by exact_mod_cast hq
  have hx2 : 2≤x := by linarith
  have hx1 : 1<x := by linarith
  have hδ : 0≤(q:ℝ)-x := sub_nonneg.mpr hxq
  have hz0 : 0≤x^(j+1)*rightPhase q x m := mul_nonneg (by positivity) ht
  have hphase : rightPhase q x m=2*((q:ℝ)-x)*x^m-1 := by
    dsimp [rightPhase,phase]; ring
  have hsmall : ((q:ℝ)-x)*x^(m-1)≤1/2 := by
    dsimp [leftPhase,phase] at hs
    nlinarith
  have hD := small_displacement hqR hx hδ hsmall
  obtain ⟨cV,cS⟩ := right_corrections hqR hx hj hδ ht hphase hz
  obtain ⟨_,_,rV,rS⟩ := rational_trace_errors (by linarith : (2:ℝ)≤q) hx1 hxq hz0 hz
  obtain ⟨_,_,eV,eS⟩ := envelopes_lt hqR hx hm hδ hD
  obtain ⟨wV,wS⟩ := U_trace q x (by linarith) m j (by omega)
  have hb : (b q:ℝ)=((q:ℝ)-1)*((q:ℝ)-2) := by simp [b]
  dsimp only
  constructor
  · rw [wV,hb]
    calc
      _ ≤ _ := abs_trace_split _ _ _
      _ ≤ _ := add_le_add rV cV
      _ = ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+2*(q:ℝ)/(((q:ℝ)-1)*(x-1)))+
        (4/5)/x*(1/(x-1)^2+1/(x-1))+
        ((q:ℝ)-x)*(q:ℝ)/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1)) := by ring
      _ < _ := eV
  · rw [wS,hb]
    have rS' : |(2-x)*(((q:ℝ)-1)*((q:ℝ)-2))/(x-1)^2-
        x^(j+1)*rightPhase q x m/(x-1)+
        (((q:ℝ)-2)^2+x^(j+1)*rightPhase q x m)/((q:ℝ)-1)|≤
        ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+((q:ℝ)-1)/(x-1)+
          2*(q:ℝ)/(((q:ℝ)-1)*(x-1))) := by simpa only [mul_assoc] using rS
    have hspl := abs_trace_split
      ((2-x)*(((q:ℝ)-1)*((q:ℝ)-2))/(x-1)^2-x^(j+1)*rightPhase q x m/(x-1))
      (((q:ℝ)-x)*x^j/2*((1-rightPhase q x m)/(x-1)^2+
        ((m:ℝ)-j-1+((m:ℝ)+j+1)*rightPhase q x m)/(x-1)))
      (-((((q:ℝ)-2)^2+x^(j+1)*rightPhase q x m)/((q:ℝ)-1)))
    simp only [sub_neg_eq_add] at hspl
    calc
      _ ≤ _ := hspl
      _ ≤ _ := add_le_add rS' cS
      _ = ((q:ℝ)-x)*(2*((q:ℝ)-1)/(x-1)^2+((q:ℝ)-1)/(x-1)+2*(q:ℝ)/(((q:ℝ)-1)*(x-1)))+
        (4/5)*(1/(x*(x-1)^2)+1/(x^2*(x-1)))+
        ((q:ℝ)-x)*(q:ℝ)/x*(1/(x-1)^2+2*((m:ℝ)+1)/(x-1)) := by ring
      _ < _ := eS

end ArithmeticTopology.PronicOuterErrorBounds
#print axioms ArithmeticTopology.PronicOuterErrorBounds.leftWord_admissible
#print axioms ArithmeticTopology.PronicOuterErrorBounds.leftWord_trace
#print axioms ArithmeticTopology.PronicOuterErrorBounds.left_trace_error
#print axioms ArithmeticTopology.PronicOuterErrorBounds.right_trace_error
