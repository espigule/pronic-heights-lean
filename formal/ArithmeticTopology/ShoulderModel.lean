import ArithmeticTopology.ShortWordModel

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ShoulderMargins
open CentralWords ShortWordMargins

def wordU40 (q : ℤ) : List ℤ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, (-1) + 2*q + (-1)*q^2, (-2) + 2*q + (-1)*q^2]
def lowerU40 (q : ℝ) : ℝ := (1/2:ℝ)/q^1 + (1/2:ℝ)
def upperU40 (_q : ℝ) : ℝ := 1
def coordU40 (q t : ℝ) : ℝ := q-(lowerU40 q+(upperU40 q-lowerU40 q)*t)/q^3
def numeratorU40 (q t : ℝ) : ℝ := (-1) + 1*t + (-1)*q + (-1)*q*t + 2*q^5
theorem coordU40_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordU40 q t = numeratorU40 q t/(2*q^4) := by
  unfold coordU40 lowerU40 upperU40 numeratorU40
  field_simp [hq]
  ring

def wordU41 (q : ℤ) : List ℤ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, (-1) + 2*q + (-1)*q^2, (-2) + 2*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2]
def lowerU41 (q : ℝ) : ℝ := (1/2:ℝ)/q^2 + (1/2:ℝ)
def upperU41 (q : ℝ) : ℝ := (3/4:ℝ)/q^1 + (1/2:ℝ)
def coordU41 (q t : ℝ) : ℝ := q-(lowerU41 q+(upperU41 q-lowerU41 q)*t)/q^3
def numeratorU41 (q t : ℝ) : ℝ := (-2) + 2*t + (-3)*q*t + (-2)*q^2 + 4*q^6
theorem coordU41_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordU41 q t = numeratorU41 q t/(4*q^5) := by
  unfold coordU41 lowerU41 upperU41 numeratorU41
  field_simp [hq]
  ring

def wordU42 (q : ℤ) : List ℤ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, (-1) + 2*q + (-1)*q^2, (-2) + 2*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2]
def lowerU42 (q : ℝ) : ℝ := (1/2:ℝ)/q^3 + (1/2:ℝ)
def upperU42 (q : ℝ) : ℝ := (3/4:ℝ)/q^2 + (1/2:ℝ)
def coordU42 (q t : ℝ) : ℝ := q-(lowerU42 q+(upperU42 q-lowerU42 q)*t)/q^3
def numeratorU42 (q t : ℝ) : ℝ := (-2) + 2*t + (-3)*q*t + (-2)*q^3 + 4*q^7
theorem coordU42_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordU42 q t = numeratorU42 q t/(4*q^6) := by
  unfold coordU42 lowerU42 upperU42 numeratorU42
  field_simp [hq]
  ring

def wordU43 (q : ℤ) : List ℤ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, (-1) + 2*q + (-1)*q^2, (-2) + 2*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2]
def lowerU43 (q : ℝ) : ℝ := (5/4:ℝ)/q^4 + (1/2:ℝ)
def upperU43 (q : ℝ) : ℝ := (3/4:ℝ)/q^3 + (1/2:ℝ)
def coordU43 (q t : ℝ) : ℝ := q-(lowerU43 q+(upperU43 q-lowerU43 q)*t)/q^3
def numeratorU43 (q t : ℝ) : ℝ := (-5) + 5*t + (-3)*q*t + (-2)*q^4 + 4*q^8
theorem coordU43_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordU43 q t = numeratorU43 q t/(4*q^7) := by
  unfold coordU43 lowerU43 upperU43 numeratorU43
  field_simp [hq]
  ring

def wordU44 (q : ℤ) : List ℤ := [(-1) + 2*q, (-1) + 2*q + (-1)*q^2, (-1) + 2*q + (-1)*q^2, (-2) + 2*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2, (-2) + 3*q + (-1)*q^2]
def lowerU44 (q : ℝ) : ℝ := (3/4:ℝ)/q^4 + (1/2:ℝ)
def upperU44 (q : ℝ) : ℝ := (5/4:ℝ)/q^4 + (1/2:ℝ)
def coordU44 (q t : ℝ) : ℝ := q-(lowerU44 q+(upperU44 q-lowerU44 q)*t)/q^3
def numeratorU44 (q t : ℝ) : ℝ := (-3) + (-2)*t + (-2)*q^4 + 4*q^8
theorem coordU44_fraction {q : ℝ} (hq : q ≠ 0) (t : ℝ) :
  coordU44 q t = numeratorU44 q t/(4*q^7) := by
  unfold coordU44 lowerU44 upperU44 numeratorU44
  field_simp [hq]
  ring

end ArithmeticTopology.ShoulderMargins
#print axioms ArithmeticTopology.ShoulderMargins.coordU40_fraction
#print axioms ArithmeticTopology.ShoulderMargins.coordU41_fraction
#print axioms ArithmeticTopology.ShoulderMargins.coordU42_fraction
#print axioms ArithmeticTopology.ShoulderMargins.coordU43_fraction
#print axioms ArithmeticTopology.ShoulderMargins.coordU44_fraction
