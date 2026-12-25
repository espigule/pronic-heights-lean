import ArithmeticTopology.ShortWordModel
import Mathlib.Tactic.Positivity

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ShortWordRealMargins
/-- The same displayed (P,V) recurrence, extended polynomially to real digits. -/
def step (x : ℝ) (s : ℝ×ℝ) (d : ℝ) : ℝ×ℝ :=
  (x*s.1-d,x*s.2+x*s.1-d)
def run (x : ℝ) (s : ℝ×ℝ) : List ℝ → ℝ×ℝ
  | [] => s
  | d::ds => run x (step x s d) ds


def marginV (q : ℝ) (x : ℝ) (ds : List ℝ) (sign : ℝ) : ℝ :=
  2*((q:ℝ)*(q-1))+1-2*x+sign*2*x^2*(run x (1,1) ds).2
def marginS (q : ℝ) (x : ℝ) (ds : List ℝ) (sign : ℝ) : ℝ :=
  2*((q:ℝ)*(q-1))+1+sign*2*x*((run x (1,1) ds).1+(run x (1,1) ds).2)

def wordA2 (q : ℝ) : List ℝ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2]
def lowerA2 (q : ℝ) : ℝ := 1/q^2-1/q^3
def upperA2 (q : ℝ) : ℝ := 1/(2*q)-1/(4*q^2)
def coordA2 (q t : ℝ) : ℝ := q-(lowerA2 q+(upperA2 q-lowerA2 q)*t)
def numeratorA2 (q t : ℝ) : ℝ := 4 + (-4)*t + (-4)*q + 5*q*t + (-2)*q^2*t + 4*q^4
theorem coordA2_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordA2 q t = numeratorA2 q t/(4*q^3) := by
  unfold coordA2 lowerA2 upperA2 numeratorA2
  field_simp [hq]
  ring

def wordB2 (q : ℝ) : List ℝ := [(-1) + 2*q, (-2) + 2*q + (-1)*q^2]
def lowerB2 (q : ℝ) : ℝ := 1/(2*q)+1/(2*q^2)
def upperB2 (q : ℝ) : ℝ := 1/q
def coordB2 (q t : ℝ) : ℝ := q-(lowerB2 q+(upperB2 q-lowerB2 q)*t)
def numeratorB2 (q t : ℝ) : ℝ := (-1) + 1*t + (-1)*q + (-1)*q*t + 2*q^3
theorem coordB2_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordB2 q t = numeratorB2 q t/(2*q^2) := by
  unfold coordB2 lowerB2 upperB2 numeratorB2
  field_simp [hq]
  ring

def wordA3 (q : ℝ) : List ℝ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, (-1) + 2*q + (-1)*q^2]
def lowerA3 (q : ℝ) : ℝ := 1/q^3
def upperA3 (q : ℝ) : ℝ := 1/(2*q^2)-1/(3*q^3)
def coordA3 (q t : ℝ) : ℝ := q-(lowerA3 q+(upperA3 q-lowerA3 q)*t)
def numeratorA3 (q t : ℝ) : ℝ := (-6) + 8*t + (-3)*q*t + 6*q^4
theorem coordA3_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordA3 q t = numeratorA3 q t/(6*q^3) := by
  unfold coordA3 lowerA3 upperA3 numeratorA3
  field_simp [hq]
  ring

def wordB3 (q : ℝ) : List ℝ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, (-2) + 2*q + (-1)*q^2]
def lowerB3 (q : ℝ) : ℝ := 1/(2*q^2)+1/(2*q^3)
def upperB3 (q : ℝ) : ℝ := 1/q^2
def coordB3 (q t : ℝ) : ℝ := q-(lowerB3 q+(upperB3 q-lowerB3 q)*t)
def numeratorB3 (q t : ℝ) : ℝ := (-1) + 1*t + (-1)*q + (-1)*q*t + 2*q^4
theorem coordB3_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordB3 q t = numeratorB3 q t/(2*q^3) := by
  unfold coordB3 lowerB3 upperB3 numeratorB3
  field_simp [hq]
  ring

def wordL3 (q : ℝ) : List ℝ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, 1*q + (-1)*q^2]
def lowerL3 (q : ℝ) : ℝ := 1/(2*q)-1/(4*q^2)
def upperL3 (q : ℝ) : ℝ := 1/(2*q)-3/(4*q^3)
def coordL3 (q t : ℝ) : ℝ := q-(lowerL3 q+(upperL3 q-lowerL3 q)*t)
def numeratorL3 (q t : ℝ) : ℝ := 3*t + 1*q + (-1)*q*t + (-2)*q^2 + 4*q^4
theorem coordL3_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordL3 q t = numeratorL3 q t/(4*q^3) := by
  unfold coordL3 lowerL3 upperL3 numeratorL3
  field_simp [hq]
  ring

def wordU3 (q : ℝ) : List ℝ := [(-1) + 2*q, (-2) + 2*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2]
def lowerU3 (q : ℝ) : ℝ := 1/(2*q)+3/(4*q^3)
def upperU3 (q : ℝ) : ℝ := 1/(2*q)+1/(2*q^2)
def coordU3 (q t : ℝ) : ℝ := q-(lowerU3 q+(upperU3 q-lowerU3 q)*t)
def numeratorU3 (q t : ℝ) : ℝ := (-3) + 3*t + (-2)*q*t + (-2)*q^2 + 4*q^4
theorem coordU3_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordU3 q t = numeratorU3 q t/(4*q^3) := by
  unfold coordU3 lowerU3 upperU3 numeratorU3
  field_simp [hq]
  ring

/-- Integer specializations coincide with the actual admissible-word recurrence. -/
theorem run_int_digits (x : ℝ) (s : ℝ×ℝ) (ds : List ℤ) :
    run x s (ds.map (fun d : ℤ => (d:ℝ))) = CentralWords.run x s ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,run,CentralWords.run]
    exact ih (step x s (d:ℝ))

theorem wordA2_cast (q : ℤ) :
    wordA2 (q:ℝ)=(ShortWordMargins.wordA2 q).map (fun d : ℤ => (d:ℝ)) := by
  simp [wordA2,ShortWordMargins.wordA2]

theorem wordB2_cast (q : ℤ) :
    wordB2 (q:ℝ)=(ShortWordMargins.wordB2 q).map (fun d : ℤ => (d:ℝ)) := by
  simp [wordB2,ShortWordMargins.wordB2]

theorem wordA3_cast (q : ℤ) :
    wordA3 (q:ℝ)=(ShortWordMargins.wordA3 q).map (fun d : ℤ => (d:ℝ)) := by
  simp [wordA3,ShortWordMargins.wordA3]

theorem wordB3_cast (q : ℤ) :
    wordB3 (q:ℝ)=(ShortWordMargins.wordB3 q).map (fun d : ℤ => (d:ℝ)) := by
  simp [wordB3,ShortWordMargins.wordB3]

theorem wordL3_cast (q : ℤ) :
    wordL3 (q:ℝ)=(ShortWordMargins.wordL3 q).map (fun d : ℤ => (d:ℝ)) := by
  simp [wordL3,ShortWordMargins.wordL3]

theorem wordU3_cast (q : ℤ) :
    wordU3 (q:ℝ)=(ShortWordMargins.wordU3 q).map (fun d : ℤ => (d:ℝ)) := by
  simp [wordU3,ShortWordMargins.wordU3]

end ArithmeticTopology.ShortWordRealMargins
#print axioms ArithmeticTopology.ShortWordRealMargins.coordA2_fraction
#print axioms ArithmeticTopology.ShortWordRealMargins.coordB2_fraction
#print axioms ArithmeticTopology.ShortWordRealMargins.coordA3_fraction
#print axioms ArithmeticTopology.ShortWordRealMargins.coordB3_fraction
#print axioms ArithmeticTopology.ShortWordRealMargins.coordL3_fraction
#print axioms ArithmeticTopology.ShortWordRealMargins.coordU3_fraction

#print axioms ArithmeticTopology.ShortWordRealMargins.run_int_digits
#print axioms ArithmeticTopology.ShortWordRealMargins.wordA2_cast
#print axioms ArithmeticTopology.ShortWordRealMargins.wordB2_cast
#print axioms ArithmeticTopology.ShortWordRealMargins.wordA3_cast
#print axioms ArithmeticTopology.ShortWordRealMargins.wordB3_cast
#print axioms ArithmeticTopology.ShortWordRealMargins.wordL3_cast
#print axioms ArithmeticTopology.ShortWordRealMargins.wordU3_cast
