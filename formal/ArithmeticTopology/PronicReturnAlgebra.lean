import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace ArithmeticTopology.PronicReturnAlgebra
set_option maxHeartbeats 1000000

theorem coordinate_differences (q x H A T M G Gq L : ℝ)
    (hq : q-1≠0) (hx : x-1≠0) :
    ((H+x^2*A*(A-1))/(x-1)-(q-x)*A*G)-(H-q^2/4)/(q-1)=
      (q-x)*((H-1/4)/((q-1)*(x-1))+1/4)+(x*(1/2-A))^2/(x-1)-(q-x)*A*G ∧
    (-H/(x-1)^2+x^2*A*(A-1)*(2*x-3)/(x-1)^2-x^2*T/(x-1)+2*x*A*G+
      (q-x)*((M-1)*x*T/(x-1)+A*G*L))-
      (-H/(q-1)^2-q^2*(2*q-3)/(4*(q-1)^2)-q^2*T/(q-1)+q*Gq)=
      (q-x)*(-(H-1/4)/((q-1)*(x-1))*(1/(q-1)+1/(x-1))+1/2+T-T/((q-1)*(x-1)))+
      (x*G-q*Gq)+(x*(1/2-A))^2*(2*(x-1)-1)/(x-1)^2-2*(x*(1/2-A))*G+
      (q-x)*((M-1)*(x/(x-1))*T+A*G*L) := by
  constructor <;> field_simp [hq,hx] <;> ring

end ArithmeticTopology.PronicReturnAlgebra
#print axioms ArithmeticTopology.PronicReturnAlgebra.coordinate_differences
