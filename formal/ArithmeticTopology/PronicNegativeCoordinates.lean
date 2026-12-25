import ArithmeticTopology.PronicFixedCoordinates

/-! Actual words and exact physical coordinates at negative fixed offsets. -/
set_option maxHeartbeats 1200000
noncomputable section
namespace ArithmeticTopology.PronicNegativeCoordinates
open CentralWords PronicParabolicWords PronicPhaseNormalization PronicOuterWords
open PronicFixedCoordinates

def negativeW (q : ℤ) (m k : ℕ) := W q m (m-k-2)
def negativeU (q : ℤ) (m k : ℕ) := U q (m+1) (m-k)

theorem negativeW_admissible {q : ℤ} (hq : 3≤q) (m k : ℕ) :
    ∀d∈negativeW q m k,|d|≤h q := W_admissible hq _ _

theorem negativeU_admissible {q : ℤ} (hq : 3≤q) (m k : ℕ) :
    ∀d∈negativeU q m k,|d|≤h q := U_admissible hq _ _

theorem negativeW_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m k : ℕ) (hm : k+2≤m) :
    let s := leftPhase q x m
    let z := x^(m-k)*s
    let u := ((q:ℝ)-x)*x^(m-k-1)/2
    (run x (1,1) (negativeW q m k)).2=(b q:ℝ)/(x-1)^2-1+z/(x-1)+
      u*((1+s)/(x-1)^2+((k:ℝ)-(2*(m:ℝ)-k-2)*s)/(x-1)) ∧
    (run x (1,1) (negativeW q m k)).1+(run x (1,1) (negativeW q m k)).2=
      (2-x)*(b q:ℝ)/(x-1)^2-2+z/(x-1)+
      u*((1+s)/(x-1)^2+((k:ℝ)-1-(2*(m:ℝ)-k-1)*s)/(x-1)) := by
  obtain ⟨hV,hS⟩ := W_trace q x hx m (m-k-2) (by omega)
  have e1 : m-k-2+1=m-k-1 := by omega
  have e2 : m-k-2+2=m-k := by omega
  have eR : ((m-k-2:ℕ):ℝ)=(m:ℝ)-k-2 := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]; norm_num
  dsimp only [negativeW]
  constructor <;> first | rw [hS] | rw [hV]
  all_goals rw [e1,e2,eR]; ring

theorem negativeU_trace (q : ℤ) (x : ℝ) (hx : x-1≠0) (m k : ℕ) (hm : k≤m) (hm1 : 1≤m) :
    let t := rightPhase q x m
    let z := x^(m-k+1)*t
    let u := ((q:ℝ)-x)*x^(m-k)/2
    (run x (1,1) (negativeU q m k)).2=(b q:ℝ)/(x-1)^2-z/(x-1)+
      u*((1-t)/(x-1)^2+((k:ℝ)+(2*(m:ℝ)-k)*t)/(x-1)) ∧
    (run x (1,1) (negativeU q m k)).1+(run x (1,1) (negativeU q m k)).2=
      (2-x)*(b q:ℝ)/(x-1)^2-z/(x-1)+
      u*((1-t)/(x-1)^2+((k:ℝ)-1+(2*(m:ℝ)-k+1)*t)/(x-1)) := by
  obtain ⟨hV,hS⟩ := U_trace q x hx m (m-k) hm1
  have eR : ((m-k:ℕ):ℝ)=(m:ℝ)-k := Nat.cast_sub hm
  dsimp only [negativeU]
  constructor <;> first | rw [hS] | rw [hV]
  all_goals rw [eR]; ring

theorem left_weight (q : ℤ) {x : ℝ} (hx : x≠0) (m k : ℕ) (hm : k+1≤m) :
    ((q:ℝ)-x)*x^(m-k-1)/2=(1-leftPhase q x m)/(4*x^k) := by
  have he : x^(m-1)=x^(m-k-1)*x^k := by rw [←pow_add]; congr 1; omega
  dsimp [leftPhase,phase]
  rw [he]
  field_simp
  ring

theorem right_weight (q : ℤ) {x : ℝ} (hx : x≠0) (m k : ℕ) (hm : k≤m) :
    ((q:ℝ)-x)*x^(m-k)/2=(1+rightPhase q x m)/(4*x^k) := by
  have he : x^m=x^(m-k)*x^k := by rw [←pow_add]; congr 1; omega
  dsimp [rightPhase,phase]
  rw [he]
  field_simp
  ring

theorem left_central (q : ℤ) {x : ℝ} (hx : x≠0) (m k : ℕ) (hm : k≤m) :
    centralW q x m/x^k=x^(m-k)*leftPhase q x m := by
  unfold centralW
  rw [show x^m=x^(m-k)*x^k by rw [←pow_add]; congr 1; omega]
  field_simp
  ring

theorem right_central (q : ℤ) {x : ℝ} (hx : x≠0) (m k : ℕ) (hm : k≤m) :
    centralU q x m/x^k=x^(m-k+1)*rightPhase q x m := by
  unfold centralU
  rw [show x^(m+1)=x^(m-k+1)*x^k by rw [←pow_add]; congr 1; omega]
  field_simp
  ring

end ArithmeticTopology.PronicNegativeCoordinates
#print axioms ArithmeticTopology.PronicNegativeCoordinates.negativeW_admissible
#print axioms ArithmeticTopology.PronicNegativeCoordinates.negativeU_admissible
#print axioms ArithmeticTopology.PronicNegativeCoordinates.negativeW_trace
#print axioms ArithmeticTopology.PronicNegativeCoordinates.negativeU_trace
#print axioms ArithmeticTopology.PronicNegativeCoordinates.left_weight
#print axioms ArithmeticTopology.PronicNegativeCoordinates.right_weight
#print axioms ArithmeticTopology.PronicNegativeCoordinates.left_central
#print axioms ArithmeticTopology.PronicNegativeCoordinates.right_central
