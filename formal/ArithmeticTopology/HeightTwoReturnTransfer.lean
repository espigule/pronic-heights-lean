import ArithmeticTopology.HeightTwoDiamondOrbit

/-! Convert a checked reciprocal parameter band to the physical real parameter. -/
noncomputable section
namespace ArithmeticTopology.HeightTwoReturnTransfer
open HeightTwoDiamondOrbit

theorem from_reciprocal_band (a b : ℚ) (ha : 0<a)
    (hret : ∀r:ℝ, ((b⁻¹:ℚ):ℝ)≤r → r≤((a⁻¹:ℚ):ℝ) → ReturnAt r⁻¹)
    {x : ℝ} (hl : (a:ℝ)≤x) (hr : x≤(b:ℝ)) : ReturnAt x := by
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hx0 : 0<x := lt_of_lt_of_le ha0 hl
  have hb0 : (0:ℝ)<b := lt_of_lt_of_le hx0 hr
  have h0 : (b:ℝ)⁻¹≤x⁻¹ := (inv_le_inv₀ hb0 hx0).mpr hr
  have h1 : x⁻¹≤(a:ℝ)⁻¹ := (inv_le_inv₀ hx0 ha0).mpr hl
  have hh := hret x⁻¹ (by simpa using h0) (by simpa using h1)
  simpa only [inv_inv] using hh

end ArithmeticTopology.HeightTwoReturnTransfer
#print axioms ArithmeticTopology.HeightTwoReturnTransfer.from_reciprocal_band
