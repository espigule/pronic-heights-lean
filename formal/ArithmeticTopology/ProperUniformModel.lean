import ArithmeticTopology.BernsteinCertificate

/-! Exact rational functions of the full-height bent separator and its forced
digit guards, matching upper_model.py and uniform_upper.py. -/
noncomputable section
namespace ArithmeticTopology.ProperUniformModel

def kappa (p : ℝ) : ℝ := 7/8-13/(8*p)+7/(4*p^2)-15/(8*p^3)
def chartX (p z : ℝ) : ℝ := p-1/(2*p)+z/p^3
def lowerGraph (p T : ℝ) : ℝ := p-1/(2*p)+3*T/(2*p)+1/(4*p^4)
def upperGraph (p T : ℝ) : ℝ := p-1/(2*p)+T/p+kappa p/p^3
def joinHeight (p : ℝ) : ℝ := 1/p^2

def Q (p : ℝ) : ℝ := p^2-p-1
def H (x : ℝ) : ℝ := (x-1)^2
def d1 (p : ℝ) : ℝ := 2*p-1
def d2 (p : ℝ) : ℝ := -p^2+2*p-2
def d3 (p : ℝ) : ℝ := -p^2+3*p-2
def d4 (p : ℝ) : ℝ := d3 p+1

def V1 (p x : ℝ) : ℝ := 2*x-d1 p
def S1 (p x r : ℝ) : ℝ := 2*x*V1 p x-r
def V2 (p x r : ℝ) : ℝ := S1 p x r-d2 p
def S2 (p x r : ℝ) : ℝ := 2*x*V2 p x r-r*V1 p x
def V3 (p x r : ℝ) : ℝ := S2 p x r-d3 p
def S3 (p x r : ℝ) : ℝ := 2*x*V3 p x r-r*V2 p x r
def V4 (p x r : ℝ) : ℝ := S3 p x r-d4 p
def S4 (p x r : ℝ) : ℝ := 2*x*V4 p x r-r*V3 p x r
def S3max (p x r : ℝ) : ℝ := 2*x*(S2 p x r-2*x+Q p)-r*(V2 p x r-1)

def first_lower (p x _r : ℝ) : ℝ := (2*x-(d1 p-1))*H x-Q p
def first_larger_reject (p x r : ℝ) : ℝ := (-S1 p x r+2*x-Q p)*H x-Q p
def second_lower (p x r : ℝ) : ℝ := (S1 p x r-d2 p+1)*H x-Q p
def second_larger_reject (p x r : ℝ) : ℝ := (-S2 p x r+2*x-Q p)*H x-Q p
def third_lower (p x r : ℝ) : ℝ := (S2 p x r-d3 p+1)*H x-Q p
def third_larger_reject (p x r : ℝ) : ℝ := (-S3 p x r+2*x-Q p)*H x-Q p
def fourth_lower (p x r : ℝ) : ℝ := (S3 p x r-d3 p)*H x-Q p
def fourth_reject (p x r : ℝ) : ℝ := (-S4 p x r-Q p)*H x-Q p
def third_lower_plus_one (p x r : ℝ) : ℝ := (S2 p x r-d3 p)*H x-Q p
def second_lower_plus_one (p x r : ℝ) : ℝ := (S1 p x r-d2 p)*H x-Q p
def second_plus_any_third_reject (p x r : ℝ) : ℝ := (-S3max p x r-Q p)*H x-Q p
def first_lower_plus_one (p x _r : ℝ) : ℝ := (2*x-d1 p)*H x-Q p
def monotonicity_d2 (_p x r : ℝ) : ℝ := 4*x^2-r

end ArithmeticTopology.ProperUniformModel
