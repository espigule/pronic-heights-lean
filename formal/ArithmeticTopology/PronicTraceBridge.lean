import ArithmeticTopology.TraceCellChecker
import ArithmeticTopology.ShortWordModel

noncomputable section
namespace ArithmeticTopology.PronicTraceBridge
open ShortWordMargins

/-- The exact polynomial margins, with the genuine integer word, imply
planar interior at the pronic height throughout the exterior real interval. -/
theorem margins_interior {q : ℤ} {x : ℝ} (hq : 4 ≤ q)
    (hx : 1 < x) (hxq : x < (q:ℝ)) (word : List ℤ)
    (hadm : ∀ d ∈ word, |d| ≤ q*(q-1))
    (hvp : 0 < marginV q x word 1) (hvm : 0 < marginV q x word (-1))
    (hsp : 0 < marginS q x word 1) (hsm : 0 < marginS q x word (-1)) :
    (x:ℂ) ∈ interior (coreClosure (q*(q-1))) := by
  let H : ℕ := (q*(q-1)).toNat
  have hHZ : (H:ℤ) = q*(q-1) := Int.toNat_of_nonneg (by nlinarith)
  have hHR : (H:ℝ) = (q:ℝ)*(q-1) := by exact_mod_cast hHZ
  have hhZ : (1:ℤ) ≤ H := by rw [hHZ]; nlinarith
  have hh : 1 ≤ H := by exact_mod_cast hhZ
  have hqR : (4:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ) ≤ q := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hs := pow_le_pow_left₀ hx0 hxq.le 2
  have hm : (0:ℝ) ≤ q*(q-4) := mul_nonneg hq0 (by linarith)
  have hroom : x^2+2*x < 2*(H:ℝ)+1 := by rw [hHR]; nlinarith
  rw [← hHZ]
  apply TraceCellChecker.four_margin_interior hx H hh hroom word
  · simpa only [hHZ] using hadm
  all_goals
    dsimp only [marginV,marginS] at hvp hvm hsp hsm
    rw [hHR]
    nlinarith

end ArithmeticTopology.PronicTraceBridge
#print axioms ArithmeticTopology.PronicTraceBridge.margins_interior
