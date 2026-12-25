import ArithmeticTopology.ShortWordModel

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.Jq3Margins
open CentralWords ShortWordMargins

def order0 (k:ℤ):ℤ := 12+4*k
def wordR0C0 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-121) + (-88)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2]
def lowerR0C0 (_q:ℝ):ℝ := (-1/3:ℝ)
def upperR0C0 (q:ℝ):ℝ := (-2)/q^1
def coordR0C0 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C0 q+(upperR0C0 q-lowerR0C0 q)*t)/q^3
def numeratorR0C0 (q t:ℝ):ℝ := 12*t + 2*q + (-2)*q*t + (-3)*q^2 + 6*q^5
private theorem fraction_R0C0 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C0 q+(upperR0C0 q-lowerR0C0 q)*t)/q^3=
    numeratorR0C0 q t/(6*q^4) := by
  unfold lowerR0C0 upperR0C0 numeratorR0C0
  field_simp [hq]
  ring

theorem coordR0C0_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C0 k t=numeratorR0C0 (12+4*k) t/(6*(12+4*k)^4) := by
  exact fraction_R0C0 hq t

def wordR0C1 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2]
def lowerR0C1 (q:ℝ):ℝ := 1/q^1
def upperR0C1 (_q:ℝ):ℝ := (1/2:ℝ)
def coordR0C1 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C1 q+(upperR0C1 q-lowerR0C1 q)*t)/q^3
def numeratorR0C1 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^2 + 2*q^5
private theorem fraction_R0C1 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C1 q+(upperR0C1 q-lowerR0C1 q)*t)/q^3=
    numeratorR0C1 q t/(2*q^4) := by
  unfold lowerR0C1 upperR0C1 numeratorR0C1
  field_simp [hq]
  ring

theorem coordR0C1_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C1 k t=numeratorR0C1 (12+4*k) t/(2*(12+4*k)^4) := by
  exact fraction_R0C1 hq t

def wordR0C2 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2]
def lowerR0C2 (q:ℝ):ℝ := (-2)/q^1
def upperR0C2 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def coordR0C2 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C2 q+(upperR0C2 q-lowerR0C2 q)*t)/q^3
def numeratorR0C2 (q t:ℝ):ℝ := 4 + (-3)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R0C2 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C2 q+(upperR0C2 q-lowerR0C2 q)*t)/q^3=
    numeratorR0C2 q t/(2*q^4) := by
  unfold lowerR0C2 upperR0C2 numeratorR0C2
  field_simp [hq]
  ring

theorem coordR0C2_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C2 k t=numeratorR0C2 (12+4*k) t/(2*(12+4*k)^4) := by
  exact fraction_R0C2 hq t

def wordR0C3 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2]
def lowerR0C3 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def upperR0C3 (q:ℝ):ℝ := (-2)/q^2
def coordR0C3 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C3 q+(upperR0C3 q-lowerR0C3 q)*t)/q^3
def numeratorR0C3 (q t:ℝ):ℝ := 4*t + 1*q + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R0C3 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C3 q+(upperR0C3 q-lowerR0C3 q)*t)/q^3=
    numeratorR0C3 q t/(2*q^5) := by
  unfold lowerR0C3 upperR0C3 numeratorR0C3
  field_simp [hq]
  ring

theorem coordR0C3_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C3 k t=numeratorR0C3 (12+4*k) t/(2*(12+4*k)^5) := by
  exact fraction_R0C3 hq t

def wordR0C4 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2]
def lowerR0C4 (q:ℝ):ℝ := 1/q^2
def upperR0C4 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def coordR0C4 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C4 q+(upperR0C4 q-lowerR0C4 q)*t)/q^3
def numeratorR0C4 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R0C4 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C4 q+(upperR0C4 q-lowerR0C4 q)*t)/q^3=
    numeratorR0C4 q t/(2*q^5) := by
  unfold lowerR0C4 upperR0C4 numeratorR0C4
  field_simp [hq]
  ring

theorem coordR0C4_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C4 k t=numeratorR0C4 (12+4*k) t/(2*(12+4*k)^5) := by
  exact fraction_R0C4 hq t

def wordR0C5 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2]
def lowerR0C5 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def upperR0C5 (q:ℝ):ℝ := 1/q^1
def coordR0C5 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C5 q+(upperR0C5 q-lowerR0C5 q)*t)/q^3
def numeratorR0C5 (q t:ℝ):ℝ := (-1) + (-1)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R0C5 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C5 q+(upperR0C5 q-lowerR0C5 q)*t)/q^3=
    numeratorR0C5 q t/(2*q^4) := by
  unfold lowerR0C5 upperR0C5 numeratorR0C5
  field_simp [hq]
  ring

theorem coordR0C5_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C5 k t=numeratorR0C5 (12+4*k) t/(2*(12+4*k)^4) := by
  exact fraction_R0C5 hq t

def wordR0C6 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2]
def lowerR0C6 (q:ℝ):ℝ := (-2)/q^2
def upperR0C6 (_q:ℝ):ℝ := 0
def coordR0C6 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C6 q+(upperR0C6 q-lowerR0C6 q)*t)/q^3
def numeratorR0C6 (q t:ℝ):ℝ := 4 + (-4)*t + (-1)*q^3 + 2*q^6
private theorem fraction_R0C6 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C6 q+(upperR0C6 q-lowerR0C6 q)*t)/q^3=
    numeratorR0C6 q t/(2*q^5) := by
  unfold lowerR0C6 upperR0C6 numeratorR0C6
  field_simp [hq]
  ring

theorem coordR0C6_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C6 k t=numeratorR0C6 (12+4*k) t/(2*(12+4*k)^5) := by
  exact fraction_R0C6 hq t

def wordR0C7 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2]
def lowerR0C7 (_q:ℝ):ℝ := 0
def upperR0C7 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def coordR0C7 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C7 q+(upperR0C7 q-lowerR0C7 q)*t)/q^3
def numeratorR0C7 (q t:ℝ):ℝ := 16*t + (-3)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R0C7 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C7 q+(upperR0C7 q-lowerR0C7 q)*t)/q^3=
    numeratorR0C7 q t/(8*q^6) := by
  unfold lowerR0C7 upperR0C7 numeratorR0C7
  field_simp [hq]
  ring

theorem coordR0C7_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C7 k t=numeratorR0C7 (12+4*k) t/(8*(12+4*k)^6) := by
  exact fraction_R0C7 hq t

def wordR0C8 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2]
def lowerR0C8 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def upperR0C8 (q:ℝ):ℝ := 1/q^2
def coordR0C8 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C8 q+(upperR0C8 q-lowerR0C8 q)*t)/q^3
def numeratorR0C8 (q t:ℝ):ℝ := (-8) + 8*t + (-3)*q + (-5)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R0C8 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C8 q+(upperR0C8 q-lowerR0C8 q)*t)/q^3=
    numeratorR0C8 q t/(8*q^6) := by
  unfold lowerR0C8 upperR0C8 numeratorR0C8
  field_simp [hq]
  ring

theorem coordR0C8_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C8 k t=numeratorR0C8 (12+4*k) t/(8*(12+4*k)^6) := by
  exact fraction_R0C8 hq t

def wordR0C9 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2]
def lowerR0C9 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def upperR0C9 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR0C9 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C9 q+(upperR0C9 q-lowerR0C9 q)*t)/q^3
def numeratorR0C9 (q t:ℝ):ℝ := 16 + (-4)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R0C9 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C9 q+(upperR0C9 q-lowerR0C9 q)*t)/q^3=
    numeratorR0C9 q t/(8*q^6) := by
  unfold lowerR0C9 upperR0C9 numeratorR0C9
  field_simp [hq]
  ring

theorem coordR0C9_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C9 k t=numeratorR0C9 (12+4*k) t/(8*(12+4*k)^6) := by
  exact fraction_R0C9 hq t

def wordR0C10 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2, (-13) + (-5)*k]
def lowerR0C10 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR0C10 (q:ℝ):ℝ := (-1)/q^3 + (3/8:ℝ)/q^2
def coordR0C10 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C10 q+(upperR0C10 q-lowerR0C10 q)*t)/q^3
def numeratorR0C10 (q t:ℝ):ℝ := 12 + (-4)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R0C10 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C10 q+(upperR0C10 q-lowerR0C10 q)*t)/q^3=
    numeratorR0C10 q t/(8*q^6) := by
  unfold lowerR0C10 upperR0C10 numeratorR0C10
  field_simp [hq]
  ring

theorem coordR0C10_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C10 k t=numeratorR0C10 (12+4*k) t/(8*(12+4*k)^6) := by
  exact fraction_R0C10 hq t

def wordR0C11 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2, (-14) + (-5)*k]
def lowerR0C11 (q:ℝ):ℝ := (-1)/q^3 + (3/8:ℝ)/q^2
def upperR0C11 (q:ℝ):ℝ := (-3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR0C11 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C11 q+(upperR0C11 q-lowerR0C11 q)*t)/q^3
def numeratorR0C11 (q t:ℝ):ℝ := 8 + (-2)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R0C11 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C11 q+(upperR0C11 q-lowerR0C11 q)*t)/q^3=
    numeratorR0C11 q t/(8*q^6) := by
  unfold lowerR0C11 upperR0C11 numeratorR0C11
  field_simp [hq]
  ring

theorem coordR0C11_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C11 k t=numeratorR0C11 (12+4*k) t/(8*(12+4*k)^6) := by
  exact fraction_R0C11 hq t

def wordR0C12 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2, (-12) + (-4)*k, 131 + 91*k + 16*k^2]
def lowerR0C12 (q:ℝ):ℝ := (-3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR0C12 (q:ℝ):ℝ := (-1/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR0C12 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C12 q+(upperR0C12 q-lowerR0C12 q)*t)/q^3
def numeratorR0C12 (q t:ℝ):ℝ := 6 + (-2)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R0C12 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C12 q+(upperR0C12 q-lowerR0C12 q)*t)/q^3=
    numeratorR0C12 q t/(8*q^6) := by
  unfold lowerR0C12 upperR0C12 numeratorR0C12
  field_simp [hq]
  ring

theorem coordR0C12_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C12 k t=numeratorR0C12 (12+4*k) t/(8*(12+4*k)^6) := by
  exact fraction_R0C12 hq t

def wordR0C13 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2, (-12) + (-4)*k, 130 + 91*k + 16*k^2]
def lowerR0C13 (q:ℝ):ℝ := (-1/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR0C13 (q:ℝ):ℝ := (-1/2:ℝ)/q^4 + (3/8:ℝ)/q^2
def coordR0C13 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C13 q+(upperR0C13 q-lowerR0C13 q)*t)/q^3
def numeratorR0C13 (q t:ℝ):ℝ := 4*t + 4*q + (-4)*q*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R0C13 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C13 q+(upperR0C13 q-lowerR0C13 q)*t)/q^3=
    numeratorR0C13 q t/(8*q^7) := by
  unfold lowerR0C13 upperR0C13 numeratorR0C13
  field_simp [hq]
  ring

theorem coordR0C13_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C13 k t=numeratorR0C13 (12+4*k) t/(8*(12+4*k)^7) := by
  exact fraction_R0C13 hq t

def wordR0C14 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-113) + (-85)*k + (-16)*k^2]
def lowerR0C14 (q:ℝ):ℝ := (3/4:ℝ)/q^4 + (3/8:ℝ)/q^2
def upperR0C14 (q:ℝ):ℝ := (3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR0C14 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C14 q+(upperR0C14 q-lowerR0C14 q)*t)/q^3
def numeratorR0C14 (q t:ℝ):ℝ := (-6) + 6*t + (-6)*q*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R0C14 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C14 q+(upperR0C14 q-lowerR0C14 q)*t)/q^3=
    numeratorR0C14 q t/(8*q^7) := by
  unfold lowerR0C14 upperR0C14 numeratorR0C14
  field_simp [hq]
  ring

theorem coordR0C14_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C14 k t=numeratorR0C14 (12+4*k) t/(8*(12+4*k)^7) := by
  exact fraction_R0C14 hq t

def wordR0C15 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2]
def lowerR0C15 (q:ℝ):ℝ := (3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR0C15 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def coordR0C15 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C15 q+(upperR0C15 q-lowerR0C15 q)*t)/q^3
def numeratorR0C15 (q t:ℝ):ℝ := (-6) + (-2)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R0C15 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C15 q+(upperR0C15 q-lowerR0C15 q)*t)/q^3=
    numeratorR0C15 q t/(8*q^6) := by
  unfold lowerR0C15 upperR0C15 numeratorR0C15
  field_simp [hq]
  ring

theorem coordR0C15_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C15 k t=numeratorR0C15 (12+4*k) t/(8*(12+4*k)^6) := by
  exact fraction_R0C15 hq t

def wordR0C16 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2, (-12) + (-4)*k, 130 + 91*k + 16*k^2, 119 + 87*k + 16*k^2]
def lowerR0C16 (q:ℝ):ℝ := (-1/2:ℝ)/q^4 + (3/8:ℝ)/q^2
def upperR0C16 (q:ℝ):ℝ := (3/8:ℝ)/q^2
def coordR0C16 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C16 q+(upperR0C16 q-lowerR0C16 q)*t)/q^3
def numeratorR0C16 (q t:ℝ):ℝ := 4 + (-4)*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R0C16 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C16 q+(upperR0C16 q-lowerR0C16 q)*t)/q^3=
    numeratorR0C16 q t/(8*q^7) := by
  unfold lowerR0C16 upperR0C16 numeratorR0C16
  field_simp [hq]
  ring

theorem coordR0C16_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C16 k t=numeratorR0C16 (12+4*k) t/(8*(12+4*k)^7) := by
  exact fraction_R0C16 hq t

def wordR0C17 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-109) + (-84)*k + (-16)*k^2, (-132) + (-92)*k + (-16)*k^2, (-12) + (-4)*k, 130 + 91*k + 16*k^2, 118 + 87*k + 16*k^2]
def lowerR0C17 (q:ℝ):ℝ := (3/8:ℝ)/q^2
def upperR0C17 (q:ℝ):ℝ := (1/4:ℝ)/q^4 + (3/8:ℝ)/q^2
def coordR0C17 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C17 q+(upperR0C17 q-lowerR0C17 q)*t)/q^3
def numeratorR0C17 (q t:ℝ):ℝ := (-2)*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R0C17 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C17 q+(upperR0C17 q-lowerR0C17 q)*t)/q^3=
    numeratorR0C17 q t/(8*q^7) := by
  unfold lowerR0C17 upperR0C17 numeratorR0C17
  field_simp [hq]
  ring

theorem coordR0C17_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C17 k t=numeratorR0C17 (12+4*k) t/(8*(12+4*k)^7) := by
  exact fraction_R0C17 hq t

def wordR0C18 (k:ℤ):List ℤ := [23 + 8*k, (-121) + (-88)*k + (-16)*k^2, (-122) + (-88)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-110) + (-84)*k + (-16)*k^2, (-113) + (-85)*k + (-16)*k^2, (-113) + (-85)*k + (-16)*k^2]
def lowerR0C18 (q:ℝ):ℝ := (1/4:ℝ)/q^4 + (3/8:ℝ)/q^2
def upperR0C18 (q:ℝ):ℝ := (3/4:ℝ)/q^4 + (3/8:ℝ)/q^2
def coordR0C18 (k t:ℝ):ℝ :=
  let q:ℝ := 12+4*k
  q-1/(2*q^2)-(lowerR0C18 q+(upperR0C18 q-lowerR0C18 q)*t)/q^3
def numeratorR0C18 (q t:ℝ):ℝ := (-2) + (-4)*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R0C18 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR0C18 q+(upperR0C18 q-lowerR0C18 q)*t)/q^3=
    numeratorR0C18 q t/(8*q^7) := by
  unfold lowerR0C18 upperR0C18 numeratorR0C18
  field_simp [hq]
  ring

theorem coordR0C18_fraction {k:ℝ} (hq:12+4*k≠0) (t:ℝ) :
  coordR0C18 k t=numeratorR0C18 (12+4*k) t/(8*(12+4*k)^7) := by
  exact fraction_R0C18 hq t

def order1 (k:ℤ):ℤ := 25+4*k
def wordR1C0 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-576) + (-192)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2]
def lowerR1C0 (_q:ℝ):ℝ := (-1/3:ℝ)
def upperR1C0 (q:ℝ):ℝ := (-2)/q^1
def coordR1C0 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C0 q+(upperR1C0 q-lowerR1C0 q)*t)/q^3
def numeratorR1C0 (q t:ℝ):ℝ := 12*t + 2*q + (-2)*q*t + (-3)*q^2 + 6*q^5
private theorem fraction_R1C0 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C0 q+(upperR1C0 q-lowerR1C0 q)*t)/q^3=
    numeratorR1C0 q t/(6*q^4) := by
  unfold lowerR1C0 upperR1C0 numeratorR1C0
  field_simp [hq]
  ring

theorem coordR1C0_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C0 k t=numeratorR1C0 (25+4*k) t/(6*(25+4*k)^4) := by
  exact fraction_R1C0 hq t

def wordR1C1 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2]
def lowerR1C1 (q:ℝ):ℝ := 1/q^1
def upperR1C1 (_q:ℝ):ℝ := (1/2:ℝ)
def coordR1C1 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C1 q+(upperR1C1 q-lowerR1C1 q)*t)/q^3
def numeratorR1C1 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^2 + 2*q^5
private theorem fraction_R1C1 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C1 q+(upperR1C1 q-lowerR1C1 q)*t)/q^3=
    numeratorR1C1 q t/(2*q^4) := by
  unfold lowerR1C1 upperR1C1 numeratorR1C1
  field_simp [hq]
  ring

theorem coordR1C1_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C1 k t=numeratorR1C1 (25+4*k) t/(2*(25+4*k)^4) := by
  exact fraction_R1C1 hq t

def wordR1C2 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2]
def lowerR1C2 (q:ℝ):ℝ := (-2)/q^1
def upperR1C2 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def coordR1C2 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C2 q+(upperR1C2 q-lowerR1C2 q)*t)/q^3
def numeratorR1C2 (q t:ℝ):ℝ := 4 + (-3)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R1C2 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C2 q+(upperR1C2 q-lowerR1C2 q)*t)/q^3=
    numeratorR1C2 q t/(2*q^4) := by
  unfold lowerR1C2 upperR1C2 numeratorR1C2
  field_simp [hq]
  ring

theorem coordR1C2_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C2 k t=numeratorR1C2 (25+4*k) t/(2*(25+4*k)^4) := by
  exact fraction_R1C2 hq t

def wordR1C3 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2]
def lowerR1C3 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def upperR1C3 (q:ℝ):ℝ := (-2)/q^2
def coordR1C3 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C3 q+(upperR1C3 q-lowerR1C3 q)*t)/q^3
def numeratorR1C3 (q t:ℝ):ℝ := 4*t + 1*q + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R1C3 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C3 q+(upperR1C3 q-lowerR1C3 q)*t)/q^3=
    numeratorR1C3 q t/(2*q^5) := by
  unfold lowerR1C3 upperR1C3 numeratorR1C3
  field_simp [hq]
  ring

theorem coordR1C3_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C3 k t=numeratorR1C3 (25+4*k) t/(2*(25+4*k)^5) := by
  exact fraction_R1C3 hq t

def wordR1C4 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2]
def lowerR1C4 (q:ℝ):ℝ := 1/q^2
def upperR1C4 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def coordR1C4 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C4 q+(upperR1C4 q-lowerR1C4 q)*t)/q^3
def numeratorR1C4 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R1C4 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C4 q+(upperR1C4 q-lowerR1C4 q)*t)/q^3=
    numeratorR1C4 q t/(2*q^5) := by
  unfold lowerR1C4 upperR1C4 numeratorR1C4
  field_simp [hq]
  ring

theorem coordR1C4_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C4 k t=numeratorR1C4 (25+4*k) t/(2*(25+4*k)^5) := by
  exact fraction_R1C4 hq t

def wordR1C5 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2]
def lowerR1C5 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def upperR1C5 (q:ℝ):ℝ := 1/q^1
def coordR1C5 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C5 q+(upperR1C5 q-lowerR1C5 q)*t)/q^3
def numeratorR1C5 (q t:ℝ):ℝ := (-1) + (-1)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R1C5 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C5 q+(upperR1C5 q-lowerR1C5 q)*t)/q^3=
    numeratorR1C5 q t/(2*q^4) := by
  unfold lowerR1C5 upperR1C5 numeratorR1C5
  field_simp [hq]
  ring

theorem coordR1C5_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C5 k t=numeratorR1C5 (25+4*k) t/(2*(25+4*k)^4) := by
  exact fraction_R1C5 hq t

def wordR1C6 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2]
def lowerR1C6 (q:ℝ):ℝ := (-2)/q^2
def upperR1C6 (_q:ℝ):ℝ := 0
def coordR1C6 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C6 q+(upperR1C6 q-lowerR1C6 q)*t)/q^3
def numeratorR1C6 (q t:ℝ):ℝ := 4 + (-4)*t + (-1)*q^3 + 2*q^6
private theorem fraction_R1C6 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C6 q+(upperR1C6 q-lowerR1C6 q)*t)/q^3=
    numeratorR1C6 q t/(2*q^5) := by
  unfold lowerR1C6 upperR1C6 numeratorR1C6
  field_simp [hq]
  ring

theorem coordR1C6_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C6 k t=numeratorR1C6 (25+4*k) t/(2*(25+4*k)^5) := by
  exact fraction_R1C6 hq t

def wordR1C7 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2]
def lowerR1C7 (_q:ℝ):ℝ := 0
def upperR1C7 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def coordR1C7 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C7 q+(upperR1C7 q-lowerR1C7 q)*t)/q^3
def numeratorR1C7 (q t:ℝ):ℝ := 16*t + (-3)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R1C7 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C7 q+(upperR1C7 q-lowerR1C7 q)*t)/q^3=
    numeratorR1C7 q t/(8*q^6) := by
  unfold lowerR1C7 upperR1C7 numeratorR1C7
  field_simp [hq]
  ring

theorem coordR1C7_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C7 k t=numeratorR1C7 (25+4*k) t/(8*(25+4*k)^6) := by
  exact fraction_R1C7 hq t

def wordR1C8 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2]
def lowerR1C8 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def upperR1C8 (q:ℝ):ℝ := 1/q^2
def coordR1C8 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C8 q+(upperR1C8 q-lowerR1C8 q)*t)/q^3
def numeratorR1C8 (q t:ℝ):ℝ := (-8) + 8*t + (-3)*q + (-5)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R1C8 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C8 q+(upperR1C8 q-lowerR1C8 q)*t)/q^3=
    numeratorR1C8 q t/(8*q^6) := by
  unfold lowerR1C8 upperR1C8 numeratorR1C8
  field_simp [hq]
  ring

theorem coordR1C8_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C8 k t=numeratorR1C8 (25+4*k) t/(8*(25+4*k)^6) := by
  exact fraction_R1C8 hq t

def wordR1C9 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2]
def lowerR1C9 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def upperR1C9 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C9 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C9 q+(upperR1C9 q-lowerR1C9 q)*t)/q^3
def numeratorR1C9 (q t:ℝ):ℝ := 16 + (-4)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R1C9 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C9 q+(upperR1C9 q-lowerR1C9 q)*t)/q^3=
    numeratorR1C9 q t/(8*q^6) := by
  unfold lowerR1C9 upperR1C9 numeratorR1C9
  field_simp [hq]
  ring

theorem coordR1C9_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C9 k t=numeratorR1C9 (25+4*k) t/(8*(25+4*k)^6) := by
  exact fraction_R1C9 hq t

def wordR1C10 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2, (-29) + (-5)*k]
def lowerR1C10 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C10 (q:ℝ):ℝ := (-5/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C10 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C10 q+(upperR1C10 q-lowerR1C10 q)*t)/q^3
def numeratorR1C10 (q t:ℝ):ℝ := 12 + (-2)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R1C10 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C10 q+(upperR1C10 q-lowerR1C10 q)*t)/q^3=
    numeratorR1C10 q t/(8*q^6) := by
  unfold lowerR1C10 upperR1C10 numeratorR1C10
  field_simp [hq]
  ring

theorem coordR1C10_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C10 k t=numeratorR1C10 (25+4*k) t/(8*(25+4*k)^6) := by
  exact fraction_R1C10 hq t

def wordR1C11 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2, (-30) + (-5)*k]
def lowerR1C11 (q:ℝ):ℝ := (-5/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C11 (q:ℝ):ℝ := (-3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C11 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C11 q+(upperR1C11 q-lowerR1C11 q)*t)/q^3
def numeratorR1C11 (q t:ℝ):ℝ := 10 + (-4)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R1C11 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C11 q+(upperR1C11 q-lowerR1C11 q)*t)/q^3=
    numeratorR1C11 q t/(8*q^6) := by
  unfold lowerR1C11 upperR1C11 numeratorR1C11
  field_simp [hq]
  ring

theorem coordR1C11_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C11 k t=numeratorR1C11 (25+4*k) t/(8*(25+4*k)^6) := by
  exact fraction_R1C11 hq t

def wordR1C12 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2, (-25) + (-4)*k, 595 + 195*k + 16*k^2]
def lowerR1C12 (q:ℝ):ℝ := (-3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C12 (q:ℝ):ℝ := (-1/3:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C12 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C12 q+(upperR1C12 q-lowerR1C12 q)*t)/q^3
def numeratorR1C12 (q t:ℝ):ℝ := 8*t + 18*q + (-15)*q*t + (-9)*q^2 + (-12)*q^5 + 24*q^8
private theorem fraction_R1C12 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C12 q+(upperR1C12 q-lowerR1C12 q)*t)/q^3=
    numeratorR1C12 q t/(24*q^7) := by
  unfold lowerR1C12 upperR1C12 numeratorR1C12
  field_simp [hq]
  ring

theorem coordR1C12_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C12 k t=numeratorR1C12 (25+4*k) t/(24*(25+4*k)^7) := by
  exact fraction_R1C12 hq t

def wordR1C13 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-558) + (-189)*k + (-16)*k^2]
def lowerR1C13 (q:ℝ):ℝ := (5/6:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C13 (q:ℝ):ℝ := (1/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C13 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C13 q+(upperR1C13 q-lowerR1C13 q)*t)/q^3
def numeratorR1C13 (q t:ℝ):ℝ := (-20) + 20*t + 3*q + (-15)*q*t + (-9)*q^2 + (-12)*q^5 + 24*q^8
private theorem fraction_R1C13 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C13 q+(upperR1C13 q-lowerR1C13 q)*t)/q^3=
    numeratorR1C13 q t/(24*q^7) := by
  unfold lowerR1C13 upperR1C13 numeratorR1C13
  field_simp [hq]
  ring

theorem coordR1C13_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C13 k t=numeratorR1C13 (25+4*k) t/(24*(25+4*k)^7) := by
  exact fraction_R1C13 hq t

def wordR1C14 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-559) + (-189)*k + (-16)*k^2]
def lowerR1C14 (q:ℝ):ℝ := (1/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C14 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def coordR1C14 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C14 q+(upperR1C14 q-lowerR1C14 q)*t)/q^3
def numeratorR1C14 (q t:ℝ):ℝ := (-4) + (-4)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R1C14 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C14 q+(upperR1C14 q-lowerR1C14 q)*t)/q^3=
    numeratorR1C14 q t/(8*q^6) := by
  unfold lowerR1C14 upperR1C14 numeratorR1C14
  field_simp [hq]
  ring

theorem coordR1C14_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C14 k t=numeratorR1C14 (25+4*k) t/(8*(25+4*k)^6) := by
  exact fraction_R1C14 hq t

def wordR1C15 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-551) + (-188)*k + (-16)*k^2, (-600) + (-196)*k + (-16)*k^2, (-25) + (-4)*k, 595 + 195*k + 16*k^2, 564 + 190*k + 16*k^2]
def lowerR1C15 (q:ℝ):ℝ := (-1/3:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C15 (q:ℝ):ℝ := (1/4:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C15 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C15 q+(upperR1C15 q-lowerR1C15 q)*t)/q^3
def numeratorR1C15 (q t:ℝ):ℝ := 8 + (-14)*t + 3*q + (-9)*q^2 + (-12)*q^5 + 24*q^8
private theorem fraction_R1C15 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C15 q+(upperR1C15 q-lowerR1C15 q)*t)/q^3=
    numeratorR1C15 q t/(24*q^7) := by
  unfold lowerR1C15 upperR1C15 numeratorR1C15
  field_simp [hq]
  ring

theorem coordR1C15_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C15 k t=numeratorR1C15 (25+4*k) t/(24*(25+4*k)^7) := by
  exact fraction_R1C15 hq t

def wordR1C16 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-558) + (-189)*k + (-16)*k^2, (-564) + (-190)*k + (-16)*k^2]
def lowerR1C16 (q:ℝ):ℝ := (1/4:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C16 (q:ℝ):ℝ := (13/32:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C16 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C16 q+(upperR1C16 q-lowerR1C16 q)*t)/q^3
def numeratorR1C16 (q t:ℝ):ℝ := (-8) + (-5)*t + 4*q + (-12)*q^2 + (-16)*q^5 + 32*q^8
private theorem fraction_R1C16 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C16 q+(upperR1C16 q-lowerR1C16 q)*t)/q^3=
    numeratorR1C16 q t/(32*q^7) := by
  unfold lowerR1C16 upperR1C16 numeratorR1C16
  field_simp [hq]
  ring

theorem coordR1C16_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C16 k t=numeratorR1C16 (25+4*k) t/(32*(25+4*k)^7) := by
  exact fraction_R1C16 hq t

def wordR1C17 (k:ℤ):List ℤ := [49 + 8*k, (-576) + (-192)*k + (-16)*k^2, (-577) + (-192)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-552) + (-188)*k + (-16)*k^2, (-558) + (-189)*k + (-16)*k^2, (-565) + (-190)*k + (-16)*k^2]
def lowerR1C17 (q:ℝ):ℝ := (13/32:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR1C17 (q:ℝ):ℝ := (5/6:ℝ)/q^4 + (-1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR1C17 (k t:ℝ):ℝ :=
  let q:ℝ := 25+4*k
  q-1/(2*q^2)-(lowerR1C17 q+(upperR1C17 q-lowerR1C17 q)*t)/q^3
def numeratorR1C17 (q t:ℝ):ℝ := (-39) + (-41)*t + 12*q + (-36)*q^2 + (-48)*q^5 + 96*q^8
private theorem fraction_R1C17 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR1C17 q+(upperR1C17 q-lowerR1C17 q)*t)/q^3=
    numeratorR1C17 q t/(96*q^7) := by
  unfold lowerR1C17 upperR1C17 numeratorR1C17
  field_simp [hq]
  ring

theorem coordR1C17_fraction {k:ℝ} (hq:25+4*k≠0) (t:ℝ) :
  coordR1C17 k t=numeratorR1C17 (25+4*k) t/(96*(25+4*k)^7) := by
  exact fraction_R1C17 hq t

def order2 (k:ℤ):ℤ := 14+4*k
def wordR2C0 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-169) + (-104)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2]
def lowerR2C0 (_q:ℝ):ℝ := (-1/3:ℝ)
def upperR2C0 (q:ℝ):ℝ := (-2)/q^1
def coordR2C0 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C0 q+(upperR2C0 q-lowerR2C0 q)*t)/q^3
def numeratorR2C0 (q t:ℝ):ℝ := 12*t + 2*q + (-2)*q*t + (-3)*q^2 + 6*q^5
private theorem fraction_R2C0 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C0 q+(upperR2C0 q-lowerR2C0 q)*t)/q^3=
    numeratorR2C0 q t/(6*q^4) := by
  unfold lowerR2C0 upperR2C0 numeratorR2C0
  field_simp [hq]
  ring

theorem coordR2C0_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C0 k t=numeratorR2C0 (14+4*k) t/(6*(14+4*k)^4) := by
  exact fraction_R2C0 hq t

def wordR2C1 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2]
def lowerR2C1 (q:ℝ):ℝ := 1/q^1
def upperR2C1 (_q:ℝ):ℝ := (1/2:ℝ)
def coordR2C1 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C1 q+(upperR2C1 q-lowerR2C1 q)*t)/q^3
def numeratorR2C1 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^2 + 2*q^5
private theorem fraction_R2C1 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C1 q+(upperR2C1 q-lowerR2C1 q)*t)/q^3=
    numeratorR2C1 q t/(2*q^4) := by
  unfold lowerR2C1 upperR2C1 numeratorR2C1
  field_simp [hq]
  ring

theorem coordR2C1_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C1 k t=numeratorR2C1 (14+4*k) t/(2*(14+4*k)^4) := by
  exact fraction_R2C1 hq t

def wordR2C2 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2]
def lowerR2C2 (q:ℝ):ℝ := (-2)/q^1
def upperR2C2 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def coordR2C2 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C2 q+(upperR2C2 q-lowerR2C2 q)*t)/q^3
def numeratorR2C2 (q t:ℝ):ℝ := 4 + (-3)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R2C2 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C2 q+(upperR2C2 q-lowerR2C2 q)*t)/q^3=
    numeratorR2C2 q t/(2*q^4) := by
  unfold lowerR2C2 upperR2C2 numeratorR2C2
  field_simp [hq]
  ring

theorem coordR2C2_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C2 k t=numeratorR2C2 (14+4*k) t/(2*(14+4*k)^4) := by
  exact fraction_R2C2 hq t

def wordR2C3 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2]
def lowerR2C3 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def upperR2C3 (q:ℝ):ℝ := (-2)/q^2
def coordR2C3 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C3 q+(upperR2C3 q-lowerR2C3 q)*t)/q^3
def numeratorR2C3 (q t:ℝ):ℝ := 4*t + 1*q + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R2C3 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C3 q+(upperR2C3 q-lowerR2C3 q)*t)/q^3=
    numeratorR2C3 q t/(2*q^5) := by
  unfold lowerR2C3 upperR2C3 numeratorR2C3
  field_simp [hq]
  ring

theorem coordR2C3_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C3 k t=numeratorR2C3 (14+4*k) t/(2*(14+4*k)^5) := by
  exact fraction_R2C3 hq t

def wordR2C4 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2]
def lowerR2C4 (q:ℝ):ℝ := 1/q^2
def upperR2C4 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def coordR2C4 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C4 q+(upperR2C4 q-lowerR2C4 q)*t)/q^3
def numeratorR2C4 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R2C4 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C4 q+(upperR2C4 q-lowerR2C4 q)*t)/q^3=
    numeratorR2C4 q t/(2*q^5) := by
  unfold lowerR2C4 upperR2C4 numeratorR2C4
  field_simp [hq]
  ring

theorem coordR2C4_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C4 k t=numeratorR2C4 (14+4*k) t/(2*(14+4*k)^5) := by
  exact fraction_R2C4 hq t

def wordR2C5 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2]
def lowerR2C5 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def upperR2C5 (q:ℝ):ℝ := 1/q^1
def coordR2C5 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C5 q+(upperR2C5 q-lowerR2C5 q)*t)/q^3
def numeratorR2C5 (q t:ℝ):ℝ := (-1) + (-1)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R2C5 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C5 q+(upperR2C5 q-lowerR2C5 q)*t)/q^3=
    numeratorR2C5 q t/(2*q^4) := by
  unfold lowerR2C5 upperR2C5 numeratorR2C5
  field_simp [hq]
  ring

theorem coordR2C5_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C5 k t=numeratorR2C5 (14+4*k) t/(2*(14+4*k)^4) := by
  exact fraction_R2C5 hq t

def wordR2C6 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2]
def lowerR2C6 (q:ℝ):ℝ := (-2)/q^2
def upperR2C6 (_q:ℝ):ℝ := 0
def coordR2C6 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C6 q+(upperR2C6 q-lowerR2C6 q)*t)/q^3
def numeratorR2C6 (q t:ℝ):ℝ := 4 + (-4)*t + (-1)*q^3 + 2*q^6
private theorem fraction_R2C6 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C6 q+(upperR2C6 q-lowerR2C6 q)*t)/q^3=
    numeratorR2C6 q t/(2*q^5) := by
  unfold lowerR2C6 upperR2C6 numeratorR2C6
  field_simp [hq]
  ring

theorem coordR2C6_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C6 k t=numeratorR2C6 (14+4*k) t/(2*(14+4*k)^5) := by
  exact fraction_R2C6 hq t

def wordR2C7 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2]
def lowerR2C7 (_q:ℝ):ℝ := 0
def upperR2C7 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def coordR2C7 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C7 q+(upperR2C7 q-lowerR2C7 q)*t)/q^3
def numeratorR2C7 (q t:ℝ):ℝ := 16*t + (-3)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R2C7 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C7 q+(upperR2C7 q-lowerR2C7 q)*t)/q^3=
    numeratorR2C7 q t/(8*q^6) := by
  unfold lowerR2C7 upperR2C7 numeratorR2C7
  field_simp [hq]
  ring

theorem coordR2C7_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C7 k t=numeratorR2C7 (14+4*k) t/(8*(14+4*k)^6) := by
  exact fraction_R2C7 hq t

def wordR2C8 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2]
def lowerR2C8 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def upperR2C8 (q:ℝ):ℝ := 1/q^2
def coordR2C8 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C8 q+(upperR2C8 q-lowerR2C8 q)*t)/q^3
def numeratorR2C8 (q t:ℝ):ℝ := (-8) + 8*t + (-3)*q + (-5)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R2C8 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C8 q+(upperR2C8 q-lowerR2C8 q)*t)/q^3=
    numeratorR2C8 q t/(8*q^6) := by
  unfold lowerR2C8 upperR2C8 numeratorR2C8
  field_simp [hq]
  ring

theorem coordR2C8_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C8 k t=numeratorR2C8 (14+4*k) t/(8*(14+4*k)^6) := by
  exact fraction_R2C8 hq t

def wordR2C9 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2]
def lowerR2C9 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def upperR2C9 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C9 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C9 q+(upperR2C9 q-lowerR2C9 q)*t)/q^3
def numeratorR2C9 (q t:ℝ):ℝ := 16 + (-4)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R2C9 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C9 q+(upperR2C9 q-lowerR2C9 q)*t)/q^3=
    numeratorR2C9 q t/(8*q^6) := by
  unfold lowerR2C9 upperR2C9 numeratorR2C9
  field_simp [hq]
  ring

theorem coordR2C9_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C9 k t=numeratorR2C9 (14+4*k) t/(8*(14+4*k)^6) := by
  exact fraction_R2C9 hq t

def wordR2C10 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2, (-15) + (-5)*k]
def lowerR2C10 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C10 (q:ℝ):ℝ := (-5/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C10 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C10 q+(upperR2C10 q-lowerR2C10 q)*t)/q^3
def numeratorR2C10 (q t:ℝ):ℝ := 12 + (-2)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R2C10 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C10 q+(upperR2C10 q-lowerR2C10 q)*t)/q^3=
    numeratorR2C10 q t/(8*q^6) := by
  unfold lowerR2C10 upperR2C10 numeratorR2C10
  field_simp [hq]
  ring

theorem coordR2C10_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C10 k t=numeratorR2C10 (14+4*k) t/(8*(14+4*k)^6) := by
  exact fraction_R2C10 hq t

def wordR2C11 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2, (-16) + (-5)*k]
def lowerR2C11 (q:ℝ):ℝ := (-5/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C11 (q:ℝ):ℝ := (-1)/q^3 + (3/8:ℝ)/q^2
def coordR2C11 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C11 q+(upperR2C11 q-lowerR2C11 q)*t)/q^3
def numeratorR2C11 (q t:ℝ):ℝ := 10 + (-2)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R2C11 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C11 q+(upperR2C11 q-lowerR2C11 q)*t)/q^3=
    numeratorR2C11 q t/(8*q^6) := by
  unfold lowerR2C11 upperR2C11 numeratorR2C11
  field_simp [hq]
  ring

theorem coordR2C11_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C11 k t=numeratorR2C11 (14+4*k) t/(8*(14+4*k)^6) := by
  exact fraction_R2C11 hq t

def wordR2C12 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2, (-14) + (-4)*k, 181 + 107*k + 16*k^2]
def lowerR2C12 (q:ℝ):ℝ := (-1)/q^3 + (3/8:ℝ)/q^2
def upperR2C12 (q:ℝ):ℝ := (-3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C12 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C12 q+(upperR2C12 q-lowerR2C12 q)*t)/q^3
def numeratorR2C12 (q t:ℝ):ℝ := 8 + (-2)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R2C12 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C12 q+(upperR2C12 q-lowerR2C12 q)*t)/q^3=
    numeratorR2C12 q t/(8*q^6) := by
  unfold lowerR2C12 upperR2C12 numeratorR2C12
  field_simp [hq]
  ring

theorem coordR2C12_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C12 k t=numeratorR2C12 (14+4*k) t/(8*(14+4*k)^6) := by
  exact fraction_R2C12 hq t

def wordR2C13 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2, (-14) + (-4)*k, 180 + 107*k + 16*k^2]
def lowerR2C13 (q:ℝ):ℝ := (-3/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C13 (q:ℝ):ℝ := (-1/8:ℝ)/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C13 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C13 q+(upperR2C13 q-lowerR2C13 q)*t)/q^3
def numeratorR2C13 (q t:ℝ):ℝ := 1*t + 6*q + (-4)*q*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R2C13 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C13 q+(upperR2C13 q-lowerR2C13 q)*t)/q^3=
    numeratorR2C13 q t/(8*q^7) := by
  unfold lowerR2C13 upperR2C13 numeratorR2C13
  field_simp [hq]
  ring

theorem coordR2C13_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C13 k t=numeratorR2C13 (14+4*k) t/(8*(14+4*k)^7) := by
  exact fraction_R2C13 hq t

def wordR2C14 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-159) + (-101)*k + (-16)*k^2]
def lowerR2C14 (q:ℝ):ℝ := 1/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C14 (q:ℝ):ℝ := (5/16:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C14 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C14 q+(upperR2C14 q-lowerR2C14 q)*t)/q^3
def numeratorR2C14 (q t:ℝ):ℝ := (-16) + 16*t + 4*q + (-9)*q*t + (-6)*q^2 + (-8)*q^5 + 16*q^8
private theorem fraction_R2C14 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C14 q+(upperR2C14 q-lowerR2C14 q)*t)/q^3=
    numeratorR2C14 q t/(16*q^7) := by
  unfold lowerR2C14 upperR2C14 numeratorR2C14
  field_simp [hq]
  ring

theorem coordR2C14_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C14 k t=numeratorR2C14 (14+4*k) t/(16*(14+4*k)^7) := by
  exact fraction_R2C14 hq t

def wordR2C15 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-160) + (-101)*k + (-16)*k^2]
def lowerR2C15 (q:ℝ):ℝ := (5/16:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C15 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def coordR2C15 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C15 q+(upperR2C15 q-lowerR2C15 q)*t)/q^3
def numeratorR2C15 (q t:ℝ):ℝ := (-5) + (-11)*t + (-6)*q + (-8)*q^4 + 16*q^7
private theorem fraction_R2C15 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C15 q+(upperR2C15 q-lowerR2C15 q)*t)/q^3=
    numeratorR2C15 q t/(16*q^6) := by
  unfold lowerR2C15 upperR2C15 numeratorR2C15
  field_simp [hq]
  ring

theorem coordR2C15_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C15 k t=numeratorR2C15 (14+4*k) t/(16*(14+4*k)^6) := by
  exact fraction_R2C15 hq t

def wordR2C16 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-155) + (-100)*k + (-16)*k^2, (-182) + (-108)*k + (-16)*k^2, (-14) + (-4)*k, 180 + 107*k + 16*k^2, 159 + 101*k + 16*k^2]
def lowerR2C16 (q:ℝ):ℝ := (-1/8:ℝ)/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C16 (q:ℝ):ℝ := (3/8:ℝ)/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C16 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C16 q+(upperR2C16 q-lowerR2C16 q)*t)/q^3
def numeratorR2C16 (q t:ℝ):ℝ := 1 + (-4)*t + 2*q + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R2C16 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C16 q+(upperR2C16 q-lowerR2C16 q)*t)/q^3=
    numeratorR2C16 q t/(8*q^7) := by
  unfold lowerR2C16 upperR2C16 numeratorR2C16
  field_simp [hq]
  ring

theorem coordR2C16_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C16 k t=numeratorR2C16 (14+4*k) t/(8*(14+4*k)^7) := by
  exact fraction_R2C16 hq t

def wordR2C17 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-159) + (-101)*k + (-16)*k^2, (-166) + (-103)*k + (-16)*k^2]
def lowerR2C17 (q:ℝ):ℝ := (3/8:ℝ)/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C17 (q:ℝ):ℝ := (19/32:ℝ)/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C17 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C17 q+(upperR2C17 q-lowerR2C17 q)*t)/q^3
def numeratorR2C17 (q t:ℝ):ℝ := (-12) + (-7)*t + 8*q + (-12)*q^2 + (-16)*q^5 + 32*q^8
private theorem fraction_R2C17 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C17 q+(upperR2C17 q-lowerR2C17 q)*t)/q^3=
    numeratorR2C17 q t/(32*q^7) := by
  unfold lowerR2C17 upperR2C17 numeratorR2C17
  field_simp [hq]
  ring

theorem coordR2C17_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C17 k t=numeratorR2C17 (14+4*k) t/(32*(14+4*k)^7) := by
  exact fraction_R2C17 hq t

def wordR2C18 (k:ℤ):List ℤ := [27 + 8*k, (-169) + (-104)*k + (-16)*k^2, (-170) + (-104)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-156) + (-100)*k + (-16)*k^2, (-159) + (-101)*k + (-16)*k^2, (-167) + (-103)*k + (-16)*k^2]
def lowerR2C18 (q:ℝ):ℝ := (19/32:ℝ)/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR2C18 (q:ℝ):ℝ := 1/q^4 + (-1/4:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR2C18 (k t:ℝ):ℝ :=
  let q:ℝ := 14+4*k
  q-1/(2*q^2)-(lowerR2C18 q+(upperR2C18 q-lowerR2C18 q)*t)/q^3
def numeratorR2C18 (q t:ℝ):ℝ := (-19) + (-13)*t + 8*q + (-12)*q^2 + (-16)*q^5 + 32*q^8
private theorem fraction_R2C18 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR2C18 q+(upperR2C18 q-lowerR2C18 q)*t)/q^3=
    numeratorR2C18 q t/(32*q^7) := by
  unfold lowerR2C18 upperR2C18 numeratorR2C18
  field_simp [hq]
  ring

theorem coordR2C18_fraction {k:ℝ} (hq:14+4*k≠0) (t:ℝ) :
  coordR2C18 k t=numeratorR2C18 (14+4*k) t/(32*(14+4*k)^7) := by
  exact fraction_R2C18 hq t

def order3 (k:ℤ):ℤ := 27+4*k
def wordR3C0 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-676) + (-208)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2]
def lowerR3C0 (_q:ℝ):ℝ := (-1/3:ℝ)
def upperR3C0 (q:ℝ):ℝ := (-2)/q^1
def coordR3C0 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C0 q+(upperR3C0 q-lowerR3C0 q)*t)/q^3
def numeratorR3C0 (q t:ℝ):ℝ := 12*t + 2*q + (-2)*q*t + (-3)*q^2 + 6*q^5
private theorem fraction_R3C0 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C0 q+(upperR3C0 q-lowerR3C0 q)*t)/q^3=
    numeratorR3C0 q t/(6*q^4) := by
  unfold lowerR3C0 upperR3C0 numeratorR3C0
  field_simp [hq]
  ring

theorem coordR3C0_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C0 k t=numeratorR3C0 (27+4*k) t/(6*(27+4*k)^4) := by
  exact fraction_R3C0 hq t

def wordR3C1 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2]
def lowerR3C1 (q:ℝ):ℝ := 1/q^1
def upperR3C1 (_q:ℝ):ℝ := (1/2:ℝ)
def coordR3C1 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C1 q+(upperR3C1 q-lowerR3C1 q)*t)/q^3
def numeratorR3C1 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^2 + 2*q^5
private theorem fraction_R3C1 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C1 q+(upperR3C1 q-lowerR3C1 q)*t)/q^3=
    numeratorR3C1 q t/(2*q^4) := by
  unfold lowerR3C1 upperR3C1 numeratorR3C1
  field_simp [hq]
  ring

theorem coordR3C1_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C1 k t=numeratorR3C1 (27+4*k) t/(2*(27+4*k)^4) := by
  exact fraction_R3C1 hq t

def wordR3C2 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2]
def lowerR3C2 (q:ℝ):ℝ := (-2)/q^1
def upperR3C2 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def coordR3C2 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C2 q+(upperR3C2 q-lowerR3C2 q)*t)/q^3
def numeratorR3C2 (q t:ℝ):ℝ := 4 + (-3)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R3C2 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C2 q+(upperR3C2 q-lowerR3C2 q)*t)/q^3=
    numeratorR3C2 q t/(2*q^4) := by
  unfold lowerR3C2 upperR3C2 numeratorR3C2
  field_simp [hq]
  ring

theorem coordR3C2_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C2 k t=numeratorR3C2 (27+4*k) t/(2*(27+4*k)^4) := by
  exact fraction_R3C2 hq t

def wordR3C3 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2]
def lowerR3C3 (q:ℝ):ℝ := (-1/2:ℝ)/q^1
def upperR3C3 (q:ℝ):ℝ := (-2)/q^2
def coordR3C3 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C3 q+(upperR3C3 q-lowerR3C3 q)*t)/q^3
def numeratorR3C3 (q t:ℝ):ℝ := 4*t + 1*q + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R3C3 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C3 q+(upperR3C3 q-lowerR3C3 q)*t)/q^3=
    numeratorR3C3 q t/(2*q^5) := by
  unfold lowerR3C3 upperR3C3 numeratorR3C3
  field_simp [hq]
  ring

theorem coordR3C3_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C3 k t=numeratorR3C3 (27+4*k) t/(2*(27+4*k)^5) := by
  exact fraction_R3C3 hq t

def wordR3C4 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2]
def lowerR3C4 (q:ℝ):ℝ := 1/q^2
def upperR3C4 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def coordR3C4 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C4 q+(upperR3C4 q-lowerR3C4 q)*t)/q^3
def numeratorR3C4 (q t:ℝ):ℝ := (-2) + 2*t + (-1)*q*t + (-1)*q^3 + 2*q^6
private theorem fraction_R3C4 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C4 q+(upperR3C4 q-lowerR3C4 q)*t)/q^3=
    numeratorR3C4 q t/(2*q^5) := by
  unfold lowerR3C4 upperR3C4 numeratorR3C4
  field_simp [hq]
  ring

theorem coordR3C4_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C4 k t=numeratorR3C4 (27+4*k) t/(2*(27+4*k)^5) := by
  exact fraction_R3C4 hq t

def wordR3C5 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2]
def lowerR3C5 (q:ℝ):ℝ := (1/2:ℝ)/q^1
def upperR3C5 (q:ℝ):ℝ := 1/q^1
def coordR3C5 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C5 q+(upperR3C5 q-lowerR3C5 q)*t)/q^3
def numeratorR3C5 (q t:ℝ):ℝ := (-1) + (-1)*t + (-1)*q^2 + 2*q^5
private theorem fraction_R3C5 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C5 q+(upperR3C5 q-lowerR3C5 q)*t)/q^3=
    numeratorR3C5 q t/(2*q^4) := by
  unfold lowerR3C5 upperR3C5 numeratorR3C5
  field_simp [hq]
  ring

theorem coordR3C5_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C5 k t=numeratorR3C5 (27+4*k) t/(2*(27+4*k)^4) := by
  exact fraction_R3C5 hq t

def wordR3C6 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2]
def lowerR3C6 (q:ℝ):ℝ := (-2)/q^2
def upperR3C6 (_q:ℝ):ℝ := 0
def coordR3C6 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C6 q+(upperR3C6 q-lowerR3C6 q)*t)/q^3
def numeratorR3C6 (q t:ℝ):ℝ := 4 + (-4)*t + (-1)*q^3 + 2*q^6
private theorem fraction_R3C6 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C6 q+(upperR3C6 q-lowerR3C6 q)*t)/q^3=
    numeratorR3C6 q t/(2*q^5) := by
  unfold lowerR3C6 upperR3C6 numeratorR3C6
  field_simp [hq]
  ring

theorem coordR3C6_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C6 k t=numeratorR3C6 (27+4*k) t/(2*(27+4*k)^5) := by
  exact fraction_R3C6 hq t

def wordR3C7 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2]
def lowerR3C7 (_q:ℝ):ℝ := 0
def upperR3C7 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def coordR3C7 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C7 q+(upperR3C7 q-lowerR3C7 q)*t)/q^3
def numeratorR3C7 (q t:ℝ):ℝ := 16*t + (-3)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R3C7 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C7 q+(upperR3C7 q-lowerR3C7 q)*t)/q^3=
    numeratorR3C7 q t/(8*q^6) := by
  unfold lowerR3C7 upperR3C7 numeratorR3C7
  field_simp [hq]
  ring

theorem coordR3C7_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C7 k t=numeratorR3C7 (27+4*k) t/(8*(27+4*k)^6) := by
  exact fraction_R3C7 hq t

def wordR3C8 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2]
def lowerR3C8 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def upperR3C8 (q:ℝ):ℝ := 1/q^2
def coordR3C8 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C8 q+(upperR3C8 q-lowerR3C8 q)*t)/q^3
def numeratorR3C8 (q t:ℝ):ℝ := (-8) + 8*t + (-3)*q + (-5)*q*t + (-4)*q^4 + 8*q^7
private theorem fraction_R3C8 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C8 q+(upperR3C8 q-lowerR3C8 q)*t)/q^3=
    numeratorR3C8 q t/(8*q^6) := by
  unfold lowerR3C8 upperR3C8 numeratorR3C8
  field_simp [hq]
  ring

theorem coordR3C8_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C8 k t=numeratorR3C8 (27+4*k) t/(8*(27+4*k)^6) := by
  exact fraction_R3C8 hq t

def wordR3C9 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2]
def lowerR3C9 (q:ℝ):ℝ := (-2)/q^3 + (3/8:ℝ)/q^2
def upperR3C9 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C9 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C9 q+(upperR3C9 q-lowerR3C9 q)*t)/q^3
def numeratorR3C9 (q t:ℝ):ℝ := 16 + (-4)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R3C9 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C9 q+(upperR3C9 q-lowerR3C9 q)*t)/q^3=
    numeratorR3C9 q t/(8*q^6) := by
  unfold lowerR3C9 upperR3C9 numeratorR3C9
  field_simp [hq]
  ring

theorem coordR3C9_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C9 k t=numeratorR3C9 (27+4*k) t/(8*(27+4*k)^6) := by
  exact fraction_R3C9 hq t

def wordR3C10 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-31) + (-5)*k]
def lowerR3C10 (q:ℝ):ℝ := (-3/2:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C10 (q:ℝ):ℝ := (-11/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C10 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C10 q+(upperR3C10 q-lowerR3C10 q)*t)/q^3
def numeratorR3C10 (q t:ℝ):ℝ := 12 + (-1)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R3C10 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C10 q+(upperR3C10 q-lowerR3C10 q)*t)/q^3=
    numeratorR3C10 q t/(8*q^6) := by
  unfold lowerR3C10 upperR3C10 numeratorR3C10
  field_simp [hq]
  ring

theorem coordR3C10_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C10 k t=numeratorR3C10 (27+4*k) t/(8*(27+4*k)^6) := by
  exact fraction_R3C10 hq t

def wordR3C11 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-32) + (-5)*k]
def lowerR3C11 (q:ℝ):ℝ := (-11/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C11 (q:ℝ):ℝ := (-1)/q^3 + (3/8:ℝ)/q^2
def coordR3C11 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C11 q+(upperR3C11 q-lowerR3C11 q)*t)/q^3
def numeratorR3C11 (q t:ℝ):ℝ := 11 + (-3)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R3C11 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C11 q+(upperR3C11 q-lowerR3C11 q)*t)/q^3=
    numeratorR3C11 q t/(8*q^6) := by
  unfold lowerR3C11 upperR3C11 numeratorR3C11
  field_simp [hq]
  ring

theorem coordR3C11_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C11 k t=numeratorR3C11 (27+4*k) t/(8*(27+4*k)^6) := by
  exact fraction_R3C11 hq t

def wordR3C12 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-27) + (-4)*k, 698 + 211*k + 16*k^2]
def lowerR3C12 (q:ℝ):ℝ := (-1)/q^3 + (3/8:ℝ)/q^2
def upperR3C12 (q:ℝ):ℝ := (-7/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C12 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C12 q+(upperR3C12 q-lowerR3C12 q)*t)/q^3
def numeratorR3C12 (q t:ℝ):ℝ := 8 + (-1)*t + (-3)*q + (-4)*q^4 + 8*q^7
private theorem fraction_R3C12 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C12 q+(upperR3C12 q-lowerR3C12 q)*t)/q^3=
    numeratorR3C12 q t/(8*q^6) := by
  unfold lowerR3C12 upperR3C12 numeratorR3C12
  field_simp [hq]
  ring

theorem coordR3C12_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C12 k t=numeratorR3C12 (27+4*k) t/(8*(27+4*k)^6) := by
  exact fraction_R3C12 hq t

def wordR3C13 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-27) + (-4)*k, 697 + 211*k + 16*k^2]
def lowerR3C13 (q:ℝ):ℝ := (-7/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C13 (q:ℝ):ℝ := (-1/8:ℝ)/q^4 + (-3/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C13 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C13 q+(upperR3C13 q-lowerR3C13 q)*t)/q^3
def numeratorR3C13 (q t:ℝ):ℝ := 1*t + 7*q + (-4)*q*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R3C13 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C13 q+(upperR3C13 q-lowerR3C13 q)*t)/q^3=
    numeratorR3C13 q t/(8*q^7) := by
  unfold lowerR3C13 upperR3C13 numeratorR3C13
  field_simp [hq]
  ring

theorem coordR3C13_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C13 k t=numeratorR3C13 (27+4*k) t/(8*(27+4*k)^7) := by
  exact fraction_R3C13 hq t

def wordR3C14 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-27) + (-4)*k, 696 + 211*k + 16*k^2]
def lowerR3C14 (q:ℝ):ℝ := (3/4:ℝ)/q^4 + (-3/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C14 (q:ℝ):ℝ := (-1)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C14 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C14 q+(upperR3C14 q-lowerR3C14 q)*t)/q^3
def numeratorR3C14 (q t:ℝ):ℝ := (-6) + 14*t + 3*q + (-4)*q*t + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R3C14 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C14 q+(upperR3C14 q-lowerR3C14 q)*t)/q^3=
    numeratorR3C14 q t/(8*q^7) := by
  unfold lowerR3C14 upperR3C14 numeratorR3C14
  field_simp [hq]
  ring

theorem coordR3C14_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C14 k t=numeratorR3C14 (27+4*k) t/(8*(27+4*k)^7) := by
  exact fraction_R3C14 hq t

def wordR3C15 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2]
def lowerR3C15 (q:ℝ):ℝ := (-1/10:ℝ)/q^4 + (5/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C15 (q:ℝ):ℝ := 1/q^3 + (3/8:ℝ)/q^2
def coordR3C15 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C15 q+(upperR3C15 q-lowerR3C15 q)*t)/q^3
def numeratorR3C15 (q t:ℝ):ℝ := 4 + (-4)*t + (-25)*q + (-15)*q*t + (-15)*q^2 + (-20)*q^5 + 40*q^8
private theorem fraction_R3C15 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C15 q+(upperR3C15 q-lowerR3C15 q)*t)/q^3=
    numeratorR3C15 q t/(40*q^7) := by
  unfold lowerR3C15 upperR3C15 numeratorR3C15
  field_simp [hq]
  ring

theorem coordR3C15_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C15 k t=numeratorR3C15 (27+4*k) t/(40*(27+4*k)^7) := by
  exact fraction_R3C15 hq t

def wordR3C16 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-27) + (-4)*k, 697 + 211*k + 16*k^2, 650 + 204*k + 16*k^2]
def lowerR3C16 (q:ℝ):ℝ := (-1/8:ℝ)/q^4 + (-3/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C16 (q:ℝ):ℝ := (3/8:ℝ)/q^4 + (-3/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C16 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C16 q+(upperR3C16 q-lowerR3C16 q)*t)/q^3
def numeratorR3C16 (q t:ℝ):ℝ := 1 + (-4)*t + 3*q + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R3C16 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C16 q+(upperR3C16 q-lowerR3C16 q)*t)/q^3=
    numeratorR3C16 q t/(8*q^7) := by
  unfold lowerR3C16 upperR3C16 numeratorR3C16
  field_simp [hq]
  ring

theorem coordR3C16_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C16 k t=numeratorR3C16 (27+4*k) t/(8*(27+4*k)^7) := by
  exact fraction_R3C16 hq t

def wordR3C17 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-27) + (-4)*k, 697 + 211*k + 16*k^2, 649 + 204*k + 16*k^2]
def lowerR3C17 (q:ℝ):ℝ := (3/8:ℝ)/q^4 + (-3/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C17 (q:ℝ):ℝ := (3/4:ℝ)/q^4 + (-3/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C17 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C17 q+(upperR3C17 q-lowerR3C17 q)*t)/q^3
def numeratorR3C17 (q t:ℝ):ℝ := (-3) + (-3)*t + 3*q + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R3C17 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C17 q+(upperR3C17 q-lowerR3C17 q)*t)/q^3=
    numeratorR3C17 q t/(8*q^7) := by
  unfold lowerR3C17 upperR3C17 numeratorR3C17
  field_simp [hq]
  ring

theorem coordR3C17_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C17 k t=numeratorR3C17 (27+4*k) t/(8*(27+4*k)^7) := by
  exact fraction_R3C17 hq t

def wordR3C18 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-27) + (-4)*k, 696 + 211*k + 16*k^2, 677 + 208*k + 16*k^2]
def lowerR3C18 (q:ℝ):ℝ := (-1)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C18 (q:ℝ):ℝ := (-3/16:ℝ)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C18 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C18 q+(upperR3C18 q-lowerR3C18 q)*t)/q^3
def numeratorR3C18 (q t:ℝ):ℝ := 16 + (-13)*t + (-2)*q + (-6)*q^2 + (-8)*q^5 + 16*q^8
private theorem fraction_R3C18 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C18 q+(upperR3C18 q-lowerR3C18 q)*t)/q^3=
    numeratorR3C18 q t/(16*q^7) := by
  unfold lowerR3C18 upperR3C18 numeratorR3C18
  field_simp [hq]
  ring

theorem coordR3C18_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C18 k t=numeratorR3C18 (27+4*k) t/(16*(27+4*k)^7) := by
  exact fraction_R3C18 hq t

def wordR3C19 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-649) + (-204)*k + (-16)*k^2, (-702) + (-212)*k + (-16)*k^2, (-27) + (-4)*k, 696 + 211*k + 16*k^2, 676 + 208*k + 16*k^2]
def lowerR3C19 (q:ℝ):ℝ := (-3/16:ℝ)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C19 (q:ℝ):ℝ := (1/4:ℝ)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C19 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C19 q+(upperR3C19 q-lowerR3C19 q)*t)/q^3
def numeratorR3C19 (q t:ℝ):ℝ := 3 + (-7)*t + (-2)*q + (-6)*q^2 + (-8)*q^5 + 16*q^8
private theorem fraction_R3C19 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C19 q+(upperR3C19 q-lowerR3C19 q)*t)/q^3=
    numeratorR3C19 q t/(16*q^7) := by
  unfold lowerR3C19 upperR3C19 numeratorR3C19
  field_simp [hq]
  ring

theorem coordR3C19_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C19 k t=numeratorR3C19 (27+4*k) t/(16*(27+4*k)^7) := by
  exact fraction_R3C19 hq t

def wordR3C20 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-657) + (-205)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2]
def lowerR3C20 (q:ℝ):ℝ := (1/4:ℝ)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C20 (q:ℝ):ℝ := (5/8:ℝ)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C20 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C20 q+(upperR3C20 q-lowerR3C20 q)*t)/q^3
def numeratorR3C20 (q t:ℝ):ℝ := (-2) + (-3)*t + (-1)*q + (-3)*q^2 + (-4)*q^5 + 8*q^8
private theorem fraction_R3C20 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C20 q+(upperR3C20 q-lowerR3C20 q)*t)/q^3=
    numeratorR3C20 q t/(8*q^7) := by
  unfold lowerR3C20 upperR3C20 numeratorR3C20
  field_simp [hq]
  ring

theorem coordR3C20_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C20 k t=numeratorR3C20 (27+4*k) t/(8*(27+4*k)^7) := by
  exact fraction_R3C20 hq t

def wordR3C21 (k:ℤ):List ℤ := [53 + 8*k, (-676) + (-208)*k + (-16)*k^2, (-677) + (-208)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-650) + (-204)*k + (-16)*k^2, (-657) + (-205)*k + (-16)*k^2]
def lowerR3C21 (q:ℝ):ℝ := (5/8:ℝ)/q^4 + (1/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def upperR3C21 (q:ℝ):ℝ := (-1/10:ℝ)/q^4 + (5/8:ℝ)/q^3 + (3/8:ℝ)/q^2
def coordR3C21 (k t:ℝ):ℝ :=
  let q:ℝ := 27+4*k
  q-1/(2*q^2)-(lowerR3C21 q+(upperR3C21 q-lowerR3C21 q)*t)/q^3
def numeratorR3C21 (q t:ℝ):ℝ := (-25) + 29*t + (-5)*q + (-20)*q*t + (-15)*q^2 + (-20)*q^5 + 40*q^8
private theorem fraction_R3C21 {q:ℝ} (hq:q≠0) (t:ℝ) :
    q-1/(2*q^2)-(lowerR3C21 q+(upperR3C21 q-lowerR3C21 q)*t)/q^3=
    numeratorR3C21 q t/(40*q^7) := by
  unfold lowerR3C21 upperR3C21 numeratorR3C21
  field_simp [hq]
  ring

theorem coordR3C21_fraction {k:ℝ} (hq:27+4*k≠0) (t:ℝ) :
  coordR3C21 k t=numeratorR3C21 (27+4*k) t/(40*(27+4*k)^7) := by
  exact fraction_R3C21 hq t

end ArithmeticTopology.Jq3Margins
#print axioms ArithmeticTopology.Jq3Margins.coordR0C0_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C1_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C2_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C3_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C4_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C5_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C6_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C7_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C8_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C9_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C10_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C11_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C12_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C13_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C14_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C15_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C16_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C17_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR0C18_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C0_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C1_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C2_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C3_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C4_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C5_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C6_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C7_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C8_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C9_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C10_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C11_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C12_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C13_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C14_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C15_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C16_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR1C17_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C0_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C1_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C2_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C3_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C4_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C5_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C6_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C7_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C8_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C9_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C10_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C11_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C12_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C13_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C14_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C15_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C16_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C17_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR2C18_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C0_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C1_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C2_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C3_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C4_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C5_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C6_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C7_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C8_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C9_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C10_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C11_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C12_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C13_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C14_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C15_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C16_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C17_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C18_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C19_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C20_fraction
#print axioms ArithmeticTopology.Jq3Margins.coordR3C21_fraction
