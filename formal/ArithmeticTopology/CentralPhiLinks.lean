import ArithmeticTopology.PronicCentralCells
import ArithmeticTopology.StrictCellChains

noncomputable section
namespace ArithmeticTopology.CentralPhiLinks
open PronicCentralCells PronicFixedCells StrictCellChains

private theorem affine_comparison {a b c d L k : ℝ}
    (h0 : b<d) (hL : a*L+b<c*L+d) (hk0 : 0≤k) (hkL : k≤L) :
    a*k+b<c*k+d := by
  by_cases h : 0≤c-a
  · have hp := mul_nonneg h hk0
    nlinarith only [h0,hp]
  · have hp := mul_le_mul_of_nonpos_left hkL (le_of_not_ge h)
    nlinarith only [hL,hp]

private theorem endpoints (q k eta : ℝ) :
    lowerV q (Phi q k [] eta)=lowerV q (Phi q 0 [] eta)+k/(q^2/(q-1)) ∧
    lowerS q (Phi q k [] eta)=lowerS q (Phi q 0 [] eta)+2*k/(q^2/(q-1)) ∧
    upperV q (Phi q k [] eta)=upperV q (Phi q 0 [] eta)+k/(q^2/(q-1)) ∧
    upperS q (Phi q k [] eta)=upperS q (Phi q 0 [] eta)+2*k/(q^2/(q-1)) := by
  dsimp [lowerV,lowerS,upperV,upperS,Phi,evolve,basePhi]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- Every intermediate translated-return link follows from the two extreme
links; the four endpoint differences are affine in the translation. -/
theorem translated_links {q eta L k : ℝ}
    (hfirst : Linked q (Phi q 0 [] eta) (Phi q 1 [] eta))
    (hlast : Linked q (Phi q L [] eta) (Phi q (L+1) [] eta))
    (hk0 : 0≤k) (hkL : k≤L) :
    Linked q (Phi q k [] eta) (Phi q (k+1) [] eta) := by
  obtain ⟨fVV,fVS,fSV,fSS⟩ := hfirst
  obtain ⟨lVV,lVS,lSV,lSS⟩ := hlast
  have e1:=endpoints q 1 eta
  have eL:=endpoints q L eta
  have eL1:=endpoints q (L+1) eta
  have ek:=endpoints q k eta
  have ek1:=endpoints q (k+1) eta
  rw [e1.1] at fVV fVS
  rw [e1.2.1] at fSV fSS
  rw [eL1.1,eL.2.2.1] at lVV
  rw [eL1.1,eL.2.2.2] at lVS
  rw [eL1.2.1,eL.2.2.1] at lSV
  rw [eL1.2.1,eL.2.2.2] at lSS
  dsimp only [Linked]
  rw [ek1.1,ek1.2.1,ek.2.2.1,ek.2.2.2]
  simp only [div_eq_mul_inv,one_mul] at fVV fVS fSV fSS lVV lVS lSV lSS ⊢
  let s : ℝ := 1/(q^2/(q-1))
  have vV := affine_comparison (a:=s) (b:=lowerV q (Phi q 0 [] eta)+s)
    (c:=s) (d:=upperV q (Phi q 0 [] eta)) (L:=L) (k:=k)
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; linarith only [fVV])
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; nlinarith only [lVV]) hk0 hkL
  have vS := affine_comparison (a:=s) (b:=lowerV q (Phi q 0 [] eta)+s)
    (c:=2*s) (d:=upperS q (Phi q 0 [] eta)) (L:=L) (k:=k)
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; linarith only [fVS])
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; nlinarith only [lVS]) hk0 hkL
  have sV := affine_comparison (a:=2*s) (b:=lowerS q (Phi q 0 [] eta)+2*s)
    (c:=s) (d:=upperV q (Phi q 0 [] eta)) (L:=L) (k:=k)
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; linarith only [fSV])
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; nlinarith only [lSV]) hk0 hkL
  have sS := affine_comparison (a:=2*s) (b:=lowerS q (Phi q 0 [] eta)+2*s)
    (c:=2*s) (d:=upperS q (Phi q 0 [] eta)) (L:=L) (k:=k)
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; linarith only [fSS])
    (by dsimp [s]; simp only [div_eq_mul_inv,one_mul]; nlinarith only [lSS]) hk0 hkL
  dsimp [s] at vV vS sV sS
  simp only [div_eq_mul_inv,one_mul] at vV vS sV sS
  exact ⟨by nlinarith only [vV],by nlinarith only [vS],
    by nlinarith only [sV],by nlinarith only [sS]⟩

end ArithmeticTopology.CentralPhiLinks
#print axioms ArithmeticTopology.CentralPhiLinks.translated_links
