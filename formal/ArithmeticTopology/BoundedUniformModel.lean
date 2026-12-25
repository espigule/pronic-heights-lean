import ArithmeticTopology.BernsteinCertificate
import Mathlib.Tactic.Positivity

/-! Rational parametrization and exact support guards for uniform bounded separators. -/
noncomputable section
namespace ArithmeticTopology.BoundedUniformModel

def X (q v w : ℝ) : ℝ :=
  q+1/2+1/(8*q)+(v+w-3/8)/(2*q^2)+(9/64-v)/q^3

def R (q v w : ℝ) : ℝ := (X q v w)^2+w/q
def H (q v w : ℝ) : ℝ := (X q v w-1)^2
def b2 (q : ℝ) : ℝ := -q^2+q
def b3 (q C : ℝ) : ℝ := -q^2+3*q/4+5/8-C

def V1 (q v w : ℝ) : ℝ := 2*X q v w-2*q
def S1 (q v w : ℝ) : ℝ := 2*X q v w*V1 q v w-R q v w
def V2 (q v w : ℝ) : ℝ := S1 q v w-b2 q
def S2 (q v w : ℝ) : ℝ := 2*X q v w*V2 q v w-R q v w*V1 q v w
def V3 (q C v w : ℝ) : ℝ := S2 q v w-b3 q C
def S3 (q C v w : ℝ) : ℝ := 2*X q v w*V3 q C v w-R q v w*V2 q v w

def first_lower (q v w : ℝ) : ℝ := (2*X q v w-(2*q-1))*H q v w-q^2
def first_upper (q v w : ℝ) : ℝ := ((2*q+3)-2*X q v w)*H q v w-q^2
def reject_first_larger (q v w : ℝ) : ℝ := (-S1 q v w+2*X q v w-q^2)*H q v w-q^2
def second_lower (q v w : ℝ) : ℝ := (S1 q v w-b2 q+1)*H q v w-q^2
def reject_second_larger (q v w : ℝ) : ℝ := (-S2 q v w+2*X q v w-q^2)*H q v w-q^2
def third_lower (q C v w : ℝ) : ℝ := (S2 q v w-b3 q C+1)*H q v w-q^2
def reject_third (q C v w : ℝ) : ℝ := (-S3 q C v w-q^2)*H q v w-q^2
def reject_second_vertical (q v w : ℝ) : ℝ := V2 q v w*H q v w-q^2

def N (q : ℝ) : ℝ := 2*q^2-5
def lens (q v w : ℝ) : ℝ := N q-R q v w-2*X q v w
def V_upper (q C v w : ℝ) : ℝ := N q-2*X q v w-2*R q v w*V3 q C v w
def V_lower (q C v w : ℝ) : ℝ := N q-2*X q v w+2*R q v w*V3 q C v w
def S_upper (q C v w : ℝ) : ℝ := N q/2-S3 q C v w
def S_lower (q C v w : ℝ) : ℝ := N q/2+S3 q C v w

end ArithmeticTopology.BoundedUniformModel
