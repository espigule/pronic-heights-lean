import ArithmeticTopology.HeightTwoComplexEntry
import ArithmeticTopology.CuspSmallScale

set_option maxHeartbeats 1600000
noncomputable section
namespace ArithmeticTopology.CuspEntryTransfer
open CentralWords HeightTwoDiamondTransfer WeightedJetPerturbation FiniteJetPerturbation

/-- The quantitative square-root cusp follows from bounded real prefixes,
strict real landing, and logarithmic and exponential word-length bounds. -/
theorem landing {r x δ y B H D κ γ L:ℝ}
    (hx:(5:ℝ)/3≤x) (hxr:x≤r) (hd:0<δ)
    (hB:0≤B) (hH:0<H) (hκ:0≤κ) (hκ1:κ≤1) (hL:0≤L)
    (hsmall:δ*(1+L)≤1/H^2)
    (hwidth:y^2≤κ^2*δ/(1+L))
    (hmargin:24*B*Real.exp 2*H*D*κ^2<γ)
    (ds:List ℤ) (hb:PrefixBound x B ds)
    (hlen:(ds.length:ℝ)+1≤H*(1+L)) (hpow:r^ds.length≤D/δ)
    (he:diamondSize (run x (1,1) ds)<1-γ) :
    diamondSize (jetRun (⟨x,y⟩:ℂ) (1,1) ds)<1 := by
  let n : ℝ := (ds.length:ℝ)+1
  have hn : 0≤n := by dsimp [n]; positivity
  have hden : 0<1+L := by linarith
  have hκsq : κ^2≤1 := by nlinarith
  have hscaled : H^2*(δ*(1+L))≤1 := by
    have hh := (le_div_iff₀ (sq_pos_of_pos hH)).mp hsmall
    nlinarith only [hh]
  have hny : n^2*y^2≤1 := by
    have h1 : n^2*y^2≤(H*(1+L))^2*(κ^2*δ/(1+L)) := by
      gcongr
    have hid : (H*(1+L))^2*(κ^2*δ/(1+L))=
        κ^2*(H^2*(δ*(1+L))) := by field_simp; ring
    rw [hid] at h1
    have h0 : 0≤H^2*(δ*(1+L)) := by positivity
    exact h1.trans ((mul_le_mul_of_nonneg_right hκsq h0).trans (by simpa using hscaled))
  obtain ⟨hp,hv⟩ := coordinate_bound hx hxr hB ds hb hny
  let E : ℝ := 6*B*Real.exp 2*y^2*n*r^ds.length
  have hr : 0≤r := by linarith
  have hE : 0≤E := by dsimp [E]; positivity
  have hbound : E≤6*B*Real.exp 2*H*D*κ^2 := by
    calc
      E ≤6*B*Real.exp 2*(κ^2*δ/(1+L))*(H*(1+L))*(D/δ) := by
        dsimp [E]
        gcongr
      _ = _ := by field_simp; ring
  have hg := HeightTwoComplexEntry.gauge_bound hE hp hv
  have hm : 4*E<γ := by nlinarith only [hbound,hmargin]
  linarith only [hg,he,hm]

end ArithmeticTopology.CuspEntryTransfer
#print axioms ArithmeticTopology.CuspEntryTransfer.landing
