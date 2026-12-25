import ArithmeticTopology.BoundedUniformModel

noncomputable section
namespace ArithmeticTopology.BoundedUniformModel

def numeratorX (q v w : ℝ) : ℝ :=
  64*q^4+32*q^3+8*q^2+32*q*v+32*q*w-12*q+9-64*v

theorem X_fraction {q v w : ℝ} (hq : q ≠ 0) :
    X q v w = numeratorX q v w/(64*q^3) := by
  unfold X numeratorX
  field_simp
  ring

end ArithmeticTopology.BoundedUniformModel
