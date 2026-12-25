import ArithmeticTopology.HeightTwoWordParameterBound
import ArithmeticTopology.ParameterPersistence
import Mathlib.Analysis.SpecialFunctions.Exp

set_option maxHeartbeats 1600000
noncomputable section
namespace ArithmeticTopology.WeightedJetPerturbation
open CentralWords

def weight (n:ℝ) (s:ℝ×ℝ) : ℝ := |s.1|+|s.2|/n
def error (n:ℝ) (s t:ℝ×ℝ) : ℝ := weight n (s.1-t.1,s.2-t.2)
def jetRun (c:ℂ) (s:ℝ×ℝ) (ds:List ℤ) : ℝ×ℝ :=
  InvariantOrbits.run (ParameterPersistence.jetStep c) ds s

theorem error_nonneg {n:ℝ} (hn:0≤n) (s t:ℝ×ℝ) : 0≤error n s t := by
  unfold error weight
  positivity

/-- Weighting the second jet coordinate by the total word length controls
the Jordan growth without an exponential loss in that length. -/
theorem step_bound {x y n B:ℝ} (hx:(5:ℝ)/3≤x) (hn:1≤n)
    (hy:n^2*y^2≤1) (hB:0≤B) (s t:ℝ×ℝ) (hsP:|s.1|≤B) (hsV:|s.2|≤B)
    (d:ℤ) :
    error n (ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d t) (step x s d) ≤
      (x*(1+2/n))*error n t s+4*B*y^2 := by
  have hx0 : 0<x := by linarith
  have hn0 : 0<n := by linarith
  let E := error n t s
  have hE : 0≤E := error_nonneg hn0.le t s
  have hP : |t.1-s.1|≤E := by dsimp [E,error,weight]; exact le_add_of_nonneg_right (by positivity)
  have hnE : |t.1-s.1|+|t.2-s.2|≤n*E := by
    have he : n*E=n*|t.1-s.1|+|t.2-s.2| := by dsimp [E,error,weight]; field_simp; ring
    rw [he]
    nlinarith [abs_nonneg (t.1-s.1)]
  have hts : |t.1-t.2|≤n*E+2*B := by
    have he : t.1-t.2=(t.1-s.1)-(t.2-s.2)+(s.1-s.2) := by ring
    rw [he]
    exact (abs_add _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans (by linarith))
  let a := y^2/x
  have ha : 0≤a := by dsimp [a]; positivity
  have hf : |(ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d t).1-(step x s d).1|≤
      x*|t.1-s.1|+a*(n*E+2*B) := by
    have he : (ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d t).1-(step x s d).1=
        x*(t.1-s.1)+a*(t.1-t.2) := by dsimp [ParameterPersistence.jetStep,step,a]; ring
    rw [he]
    calc
      _ ≤ |x*(t.1-s.1)|+|a*(t.1-t.2)| := abs_add _ _
      _ = x*|t.1-s.1|+a*|t.1-t.2| := by rw [abs_mul,abs_mul,abs_of_pos hx0,abs_of_nonneg ha]
      _ ≤ _ := by gcongr
  have hv : |(ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d t).2-(step x s d).2|≤
      x*|t.2-s.2|+x*|t.1-s.1|+a*(n*E+2*B) := by
    have he : (ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d t).2-(step x s d).2=
        x*(t.2-s.2)+((ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d t).1-(step x s d).1) := by
      dsimp [ParameterPersistence.jetStep,step]; ring
    rw [he]
    have hh := (abs_add (x*(t.2-s.2)) _).trans (add_le_add_left hf _)
    rw [abs_mul,abs_of_pos hx0] at hh
    linarith only [hh]
  have hbase : x*|t.1-s.1|+(x*|t.2-s.2|+x*|t.1-s.1|)/n ≤x*(1+1/n)*E := by
    have he : x*|t.1-s.1|+(x*|t.2-s.2|+x*|t.1-s.1|)/n=x*E+(x/n)*|t.1-s.1| := by
      dsimp [E,error,weight]; ring
    rw [he]
    calc
      _ ≤ x*E+(x/n)*E := add_le_add_left (mul_le_mul_of_nonneg_left hP (by positivity)) _
      _ = _ := by ring
  have hny : n*y^2≤1 := by
    have he : n*y^2≤n^2*y^2 := mul_le_mul_of_nonneg_right (by nlinarith : n≤n^2) (sq_nonneg y)
    exact he.trans hy
  have hcoef : (1+1/n)*a*n≤x/n := by
    dsimp [a]
    apply (le_div_iff₀ hn0).mpr
    apply (mul_le_mul_right hx0).mp
    have he : ((1+1/n)*(y^2/x)*n*n)*x=(n^2+n)*y^2 := by field_simp; ring
    rw [he]
    nlinarith only [hy,hny,hx]
  have hforce : (1+1/n)*a*(2*B)≤4*B*y^2 := by
    have hi : 1/n≤1 := (div_le_one hn0).mpr hn
    have hyx : y^2/x≤y^2 := (div_le_iff₀ hx0).mpr (by nlinarith [sq_nonneg y])
    calc
      _ ≤ 2*y^2*(2*B) := by dsimp [a]; gcongr; linarith
      _ = _ := by ring
  have hraw := add_le_add hf (div_le_div_of_nonneg_right hv hn0.le)
  change error n (ParameterPersistence.jetStep (⟨x,y⟩:ℂ) d t) (step x s d) ≤ _ at hraw
  have hsplit : x*|t.1-s.1|+a*(n*E+2*B)+
      (x*|t.2-s.2|+x*|t.1-s.1|+a*(n*E+2*B))/n =
      (x*|t.1-s.1|+(x*|t.2-s.2|+x*|t.1-s.1|)/n)+
      ((1+1/n)*a*n)*E+(1+1/n)*a*(2*B) := by ring
  rw [hsplit] at hraw
  have hc := mul_le_mul_of_nonneg_right hcoef hE
  have he : x*(1+1/n)*E+(x/n)*E=x*(1+2/n)*E := by ring
  linarith only [hraw,hbase,hc,hforce,he]

end ArithmeticTopology.WeightedJetPerturbation
#print axioms ArithmeticTopology.WeightedJetPerturbation.error_nonneg
#print axioms ArithmeticTopology.WeightedJetPerturbation.step_bound
