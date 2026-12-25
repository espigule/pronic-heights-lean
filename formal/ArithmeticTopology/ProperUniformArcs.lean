import ArithmeticTopology.ProperUniformModel
import Mathlib.Tactic.Positivity

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace ArithmeticTopology.ProperUniformArcs
open ProperUniformModel

def uniformAX (q t : ℝ) : ℝ := chartX q (3/2*t+1/(4*q))

def uniformAR (q t : ℝ) : ℝ := (uniformAX q t)^2+(t/q^2)

def uniformANumerator (q t : ℝ) : ℝ := 4*q^5-2*q^3+6*q*t+1

def uniformBX (q t : ℝ) : ℝ := chartX q (3/2+1/(4*q)+(1+kappa q-3/2-1/(4*q))*t)

def uniformBR (q t : ℝ) : ℝ := (uniformBX q t)^2+(1/q^2)

def uniformBNumerator (q t : ℝ) : ℝ := 8*q^7-4*q^5+12*q^3+2*q^2+(3*q^3-15*q^2+14*q-15)*t

def uniformCX (q t : ℝ) : ℝ := upperGraph q (1/q^2+(1-13/(4*q)-1/q^2)*t)

def uniformCR (q t : ℝ) : ℝ := (uniformCX q t)^2+(1/q^2+(1-13/(4*q)-1/q^2)*t)

def uniformCNumerator (q t : ℝ) : ℝ := 8*q^7-4*q^5+15*q^3-13*q^2+14*q-15+(8*q^5-26*q^4-8*q^3)*t

def uniformDX (q t : ℝ) : ℝ := upperGraph q (1-13*t/(4*q))

def uniformDR (q t : ℝ) : ℝ := (uniformDX q t)^2+(1-13*t/(4*q))

def uniformDNumerator (q t : ℝ) : ℝ := 8*q^7+4*q^5+7*q^3-13*q^2+14*q-15-26*q^4*t

def uniformEX (q t : ℝ) : ℝ := upperGraph q (1+(q/2-1)*t)

def uniformER (q t : ℝ) : ℝ := (uniformEX q t)^2+(1+(q/2-1)*t)

def uniformENumerator (q t : ℝ) : ℝ := 8*q^7+4*q^5+7*q^3-13*q^2+14*q-15+(4*q^6-8*q^5)*t

def fixedAX (t : ℝ) : ℝ := chartX 5 (1931/1250*t+241/5000)

def fixedAR (t : ℝ) : ℝ := (fixedAX t)^2+(t/25)

def fixedANumerator (t : ℝ) : ℝ := 3062741+7724*t

def fixedBX (t : ℝ) : ℝ := chartX 5 (1593/1000+2/125*t)

def fixedBR (t : ℝ) : ℝ := (fixedBX t)^2+(1/25)

def fixedBNumerator (t : ℝ) : ℝ := 614093+16*t

def fixedCX (t : ℝ) : ℝ := 49/10+(1/25+1051/2500*t)/5+(609/1000)/125

def fixedCR (t : ℝ) : ℝ := (fixedCX t)^2+(1/25+1051/2500*t)

def fixedCNumerator (t : ℝ) : ℝ := 614109+10510*t

def fixedDX (t : ℝ) : ℝ := 49/10+(1-1349/2500*t)/5+(609/1000)/125

def fixedDR (t : ℝ) : ℝ := (fixedDX t)^2+(1-1349/2500*t)

def fixedDNumerator (t : ℝ) : ℝ := 638109-13490*t

def fixedEX (t : ℝ) : ℝ := 49/10+(1+3/2*t)/5+(609/1000)/125

def fixedER (t : ℝ) : ℝ := (fixedEX t)^2+(1+3/2*t)

def fixedENumerator (t : ℝ) : ℝ := 638109+37500*t

theorem uniformAX_fraction {q t : ℝ} (hq : q ≠ 0) :
    uniformAX q t = uniformANumerator q t/(4*q^4) := by
  dsimp only [uniformAX, uniformANumerator, chartX, upperGraph, kappa]
  field_simp [hq]
  all_goals ring

theorem uniformBX_fraction {q t : ℝ} (hq : q ≠ 0) :
    uniformBX q t = uniformBNumerator q t/(8*q^6) := by
  dsimp only [uniformBX, uniformBNumerator, chartX, upperGraph, kappa]
  field_simp [hq]
  all_goals ring

theorem uniformCX_fraction {q t : ℝ} (hq : q ≠ 0) :
    uniformCX q t = uniformCNumerator q t/(8*q^6) := by
  dsimp only [uniformCX, uniformCNumerator, chartX, upperGraph, kappa]
  field_simp [hq]
  all_goals ring

theorem uniformDX_fraction {q t : ℝ} (hq : q ≠ 0) :
    uniformDX q t = uniformDNumerator q t/(8*q^6) := by
  dsimp only [uniformDX, uniformDNumerator, chartX, upperGraph, kappa]
  field_simp [hq]
  all_goals ring

theorem uniformEX_fraction {q t : ℝ} (hq : q ≠ 0) :
    uniformEX q t = uniformENumerator q t/(8*q^6) := by
  dsimp only [uniformEX, uniformENumerator, chartX, upperGraph, kappa]
  field_simp [hq]
  all_goals ring

theorem fixedAX_fraction {t : ℝ} :
    fixedAX t = fixedANumerator t/(625000) := by
  dsimp only [fixedAX, fixedANumerator, chartX, upperGraph, kappa]
  field_simp
  all_goals ring

theorem fixedBX_fraction {t : ℝ} :
    fixedBX t = fixedBNumerator t/(125000) := by
  dsimp only [fixedBX, fixedBNumerator, chartX, upperGraph, kappa]
  field_simp
  all_goals ring

theorem fixedCX_fraction {t : ℝ} :
    fixedCX t = fixedCNumerator t/(125000) := by
  dsimp only [fixedCX, fixedCNumerator, chartX, upperGraph, kappa]
  field_simp
  all_goals ring

theorem fixedDX_fraction {t : ℝ} :
    fixedDX t = fixedDNumerator t/(125000) := by
  dsimp only [fixedDX, fixedDNumerator, chartX, upperGraph, kappa]
  field_simp
  all_goals ring

theorem fixedEX_fraction {t : ℝ} :
    fixedEX t = fixedENumerator t/(125000) := by
  dsimp only [fixedEX, fixedENumerator, chartX, upperGraph, kappa]
  field_simp
  all_goals ring

end ArithmeticTopology.ProperUniformArcs
