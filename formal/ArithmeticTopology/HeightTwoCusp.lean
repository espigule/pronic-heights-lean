import ArithmeticTopology.HeightTwoControlledEntry
import ArithmeticTopology.CuspEntryTransfer
import ArithmeticTopology.CuspNeighborhood

set_option maxHeartbeats 2000000
noncomputable section
open Set Filter
open scoped Topology
namespace ArithmeticTopology.HeightTwoCusp
open CentralWords TribonacciParameter HeightTwoDiamondTransfer
open HeightTwoQuantitativeEntry WeightedJetPerturbation

/-- A square-root cusp with logarithmic loss lies in the actual complex
height-two core interior. Each point has an actual legal strict-entry word
with the explicit logarithmic upper bound. -/
theorem interior_width : ∃κ δ0:ℝ, 0<κ ∧ 0<δ0 ∧ δ0<1 ∧ ∀δ y:ℝ,
    0<δ → δ<δ0 → |y|≤κ*Real.sqrt (δ/(1+Real.log (1/δ))) →
    (⟨rho-δ,y⟩:ℂ)∈interior (coreClosure 2) ∧
    ∃ds:List ℤ,HeightTwoDiamond.Admissible ds ∧
      diamondSize (jetRun (⟨rho-δ,y⟩:ℂ) (1,1) ds)<1 ∧
      (ds.length:ℝ)≤Real.log (((9/80)*rho^3)/δ)/Real.log rho+6 := by
  have hr : 1<rho := rho_bounds.2.2.1
  have hr0 : 0<rho := by linarith
  have hr5 : (5:ℝ)/3<rho := by linarith [rho_bounds.1]
  have ha : 0<Real.log rho := Real.log_pos hr
  let A : ℝ := (9/80)*rho^3
  let D : ℝ := (9/80)*rho^9
  have hA : 0<A := by dsimp [A]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  let b := Real.log A/Real.log rho+6
  let H := 1/Real.log rho+|b|+2
  have hH : 0<H := by dsimp [H]; positivity
  let K := 24*100000000*Real.exp 2*H*D
  have hK : 0<K := by dsimp [K]; positivity
  obtain ⟨κ,hκ,hκ1,hmargin⟩ := CuspSmallScale.small_constant hK gamma_pos
  obtain ⟨η,hη,hη1,hentry⟩ := HeightTwoControlledEntry.near_rho
  obtain ⟨ζ,hζ,hbudget⟩ := CuspSmallScale.budget (1/H^2) (by positivity)
  obtain ⟨ε,hε,hreturn⟩ := Metric.mem_nhds_iff.mp HeightTwoComplexReturn.near_rho
  obtain ⟨ν,hν,_,hneighborhood⟩ := CuspNeighborhood.near rho ε hε
  let δ0 := min η (min ζ (min ν ((rho-5/3)/2)))
  have hδ0 : 0<δ0 := lt_min hη (lt_min hζ (lt_min hν (by linarith)))
  refine ⟨κ,δ0,hκ,hδ0,lt_of_le_of_lt (min_le_left _ _) hη1,?_⟩
  intro δ y hd hd0 hy
  have hcuts : δ<η ∧ δ<ζ ∧ δ<ν ∧ δ<(rho-5/3)/2 := by
    simpa only [δ0,lt_min_iff] using hd0
  have hd1 : δ<1 := hcuts.1.trans hη1
  have hx : (5:ℝ)/3≤rho-δ := by linarith [hcuts.2.2.2]
  have hx1 : 1<rho-δ := by linarith
  have hnorm : 1<‖(⟨rho-δ,y⟩:ℂ)‖ := hx1.trans_le (Complex.re_le_norm (⟨rho-δ,y⟩:ℂ))
  have hreal : (⟨rho-δ,y⟩:ℂ).re≠0 := by dsimp; linarith
  have hnear : (⟨rho-δ,y⟩:ℂ)∈Metric.ball (rho:ℂ) ε := by
    rw [Metric.mem_ball,dist_eq_norm]
    exact hneighborhood δ κ y hd hcuts.2.2.1 hκ.le hκ1 hy
  have hret := hreturn hnear
  obtain ⟨ds,hadm,he,hprefix,hlen,hpow⟩ := hentry δ hd hcuts.1
  let L := Real.log (1/δ)
  have hL : 0≤L := Real.log_nonneg ((le_div_iff₀ hd).mpr (by simpa using hd1.le))
  have hsmall : δ*(1+L)≤1/H^2 := (hbudget δ hd hcuts.2.1).le
  have hwidth : y^2≤κ^2*δ/(1+L) := CuspSmallScale.width_square hd hd1.le hκ.le hy
  have hid : Real.log (A/δ)/Real.log rho+6=L/Real.log rho+b := by
    dsimp [L,b]
    rw [Real.log_div hA.ne' hd.ne',one_div,Real.log_inv]
    ring
  have hlen' : (ds.length:ℝ)≤L/Real.log rho+b := by
    rw [←hid]
    exact hlen
  have hH0 : 1/Real.log rho≤H := by dsimp [H]; linarith [abs_nonneg b]
  have hH1 : |b|+1≤H := by dsimp [H]; linarith [show 0<1/Real.log rho by positivity]
  have hlength : (ds.length:ℝ)+1≤H*(1+L) := by
    have hlog := mul_le_mul_of_nonneg_right hH0 hL
    have hid' : L/Real.log rho=(1/Real.log rho)*L := by ring
    rw [hid'] at hlen'
    have hb : b≤|b| := le_abs_self b
    calc
      _ ≤ ((1/Real.log rho)*L+b)+1 := add_le_add_right hlen' 1
      _ = (1/Real.log rho)*L+(b+1) := by ring
      _ ≤ H*L+H := add_le_add hlog ((add_le_add_right hb 1).trans hH1)
      _ = _ := by ring
  have hland := CuspEntryTransfer.landing hx (by linarith : rho-δ≤rho) hd
    (by norm_num : (0:ℝ)≤100000000) hH hκ.le hκ1 hL hsmall hwidth
    (by simpa only [K] using hmargin) ds hprefix hlength hpow he
  exact ⟨HeightTwoComplexEntry.interior_of_entry hnorm hreal hret ds hadm hland,
    ds,hadm,hland,hlen⟩

end ArithmeticTopology.HeightTwoCusp
#print axioms ArithmeticTopology.HeightTwoCusp.interior_width
