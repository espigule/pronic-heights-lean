import ArithmeticTopology.HeightTwoBufferedReflection
import ArithmeticTopology.HeightTwoStrictPersistence

noncomputable section
namespace ArithmeticTopology.HeightTwoBufferedTransfer
open CentralWords HeightTwoDiamond HeightTwoBufferedReflection

def BufferedReturnAt (x:ℝ) : Prop := ∀s:ℝ×ℝ,diamond s →
  ∃ds:List ℤ,HeightTwoDiamond.Admissible ds ∧ 0<ds.length ∧ ds.length≤10 ∧
    gauge (run x s ds)≤1-(1:ℝ)/1000000000000000

theorem from_reciprocal_band (a b : ℚ) (ha : 0<a)
    (hret : ∀r:ℝ, ((b⁻¹:ℚ):ℝ)≤r → r≤((a⁻¹:ℚ):ℝ) → BufferedReturnAt r⁻¹)
    {x : ℝ} (hl : (a:ℝ)≤x) (hr : x≤(b:ℝ)) : BufferedReturnAt x := by
  have ha0 : (0:ℝ)<a := by exact_mod_cast ha
  have hx0 : 0<x := lt_of_lt_of_le ha0 hl
  have hb0 : (0:ℝ)<b := lt_of_lt_of_le hx0 hr
  have h0 : (b:ℝ)⁻¹≤x⁻¹ := (inv_le_inv₀ hb0 hx0).mpr hr
  have h1 : x⁻¹≤(a:ℝ)⁻¹ := (inv_le_inv₀ hx0 ha0).mpr hl
  have hh := hret x⁻¹ (by simpa using h0) (by simpa using h1)
  simpa only [inv_inv] using hh

theorem strict_of_buffered {x:ℝ} (h:BufferedReturnAt x) :
    HeightTwoStrictPersistence.StrictReturnAt x := by
  intro s hs
  obtain ⟨ds,hd,hn,_,he⟩ := h s hs
  refine ⟨ds,hd,hn,?_⟩
  change gauge (run x s ds)<1
  linarith

end ArithmeticTopology.HeightTwoBufferedTransfer
#print axioms ArithmeticTopology.HeightTwoBufferedTransfer.from_reciprocal_band
#print axioms ArithmeticTopology.HeightTwoBufferedTransfer.strict_of_buffered
