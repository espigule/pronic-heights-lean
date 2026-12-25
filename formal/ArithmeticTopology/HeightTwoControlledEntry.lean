import ArithmeticTopology.HeightTwoPrefixBounds
import ArithmeticTopology.HeightTwoQuantitativeEntry
import ArithmeticTopology.FiniteJetPerturbation

noncomputable section
namespace ArithmeticTopology.HeightTwoControlledEntry
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseScale HeightTwoLimitChecker
open HeightTwoDiamondTransfer HeightTwoStrictEntryMargin HeightTwoTribonacciEntry
open HeightTwoQuantitativeEntry
set_option maxHeartbeats 1200000

/-- The selected scale controls the exponential amplification of the whole
actual word, including its initial three digits and its short suffix. -/
theorem scale_power_bound {r x : ℝ} (hr : 1<r) (hx : x<r)
    {m : ℕ} (ht : phase r x m≤(9/80)*r^3) {ds : List ℤ} (hlen : ds.length≤6) :
    r^(entryWord m++ds).length≤((9/80)*r^9)/(r-x) := by
  have hd : 0<r-x := sub_pos.mpr hx
  have hr0 : 0<r := by linarith
  have hp : r^ds.length≤r^6 := pow_le_pow_right₀ hr.le hlen
  apply (le_div_iff₀ hd).mpr
  have he : r^(entryWord m++ds).length*(r-x)=phase r x m*r^ds.length := by
    rw [List.length_append,entryWord_length,pow_add]
    dsimp [phase]
    ring
  rw [he]
  calc
    _ ≤ ((9/80)*r^3)*r^6 := mul_le_mul ht hp (pow_nonneg hr0.le _) (by positivity)
    _ = (9/80)*r^9 := by rw [mul_assoc,←pow_add]

/-- Actual entry with a uniform strict margin, control at every real prefix,
and both logarithmic and exponential scale estimates. -/
theorem at_scale {r x : ℝ} (hr : cubic r=0)
    (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ)) (hx : x<r)
    {m : ℕ} (hm : 9≤m) (ht0 : 9/80≤phase r x m)
    (ht1 : phase r x m≤(9/80)*r^3) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      diamondSize (run x (1,1) ds)<1-gamma ∧
      FiniteJetPerturbation.PrefixBound x 100000000 ds ∧
      (ds.length:ℝ)≤Real.log (((9/80)*r^3)/(r-x))/Real.log r+6 ∧
      r^ds.length≤((9/80)*r^9)/(r-x) := by
  obtain ⟨ds,hds,hadm,hlen,hmargin⟩ := HeightTwoLimitCover.phase_cover hrl hrh ht0 ht1
  have hr0 : 183/100≤r := by
    have hh : (183/100:ℝ)≤(rhoLo:ℝ) := by norm_num [rhoLo]
    exact le_trans hh hrl
  have hr1 : r≤46/25 := by
    have hh : (rhoHi:ℝ)≤(46/25:ℝ) := by norm_num [rhoHi]
    exact le_trans hrh hh
  have he : diamondSize (run x (1,1) (entryWord m++ds))<1-223/46500+9/2000 := by
    apply strict_margin hr hr0 hr1 hx.le hm ht0 ht1 (ds:=ds) ?_ hlen ?_
    · simpa only [HeightTwoLimitCover.suffixes,HeightTwoSuffixParameters.suffixes,
        HeightTwoSuffixParameters.word0,HeightTwoSuffixParameters.word1,
        HeightTwoSuffixParameters.word2,HeightTwoSuffixParameters.word3,
        HeightTwoSuffixParameters.word4,HeightTwoSuffixParameters.word5,
        HeightTwoSuffixParameters.word6,HeightTwoSuffixParameters.word7] using hds
    · simpa [HeightTwoLimitChecker.norm,HeightTwoLimitChecker.limitingState,
        HeightTwoDiamondTransfer.diamondSize,HeightTwoDiamondTransfer.limitingPV,
        HeightTwoPhaseFunctions.phaseConstant,HeightTwoDiamond.coord,mu,
        div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hmargin
  have hx0 : 9/5≤x := HeightTwoErrorBudget.parameter_lower hr0 hx.le (by omega) ht1
  have hsmall : (r-x)*r^(3*m)≤1 := by
    have hp : 0<r^3 := by positivity
    have heq : phase r x m=((r-x)*r^(3*m))*r^3 := by dsimp [phase]; rw [pow_add]; ring
    rw [heq] at ht1
    have hh : (r-x)*r^(3*m)≤9/80 := (mul_le_mul_right hp).mp ht1
    linarith
  refine ⟨entryWord m++ds,?_,?_,?_,scale_length_bound (by linarith) hx ht1 hlen,
    scale_power_bound (by linarith) hx ht1 hlen⟩
  · intro d hd
    rcases List.mem_append.mp hd with ha|hb
    · exact prefix_admissible m d ha
    · exact hadm d hb
  · change diamondSize (run x (1,1) (entryWord m++ds))<1-(223/46500-9/2000)
    linarith
  · intro pre post hsplit
    exact HeightTwoPrefixBounds.split_prefix hr hx0 hx.le hr1 m hsmall ds hadm hlen pre post hsplit

/-- Uniformly controlled actual entry for every sufficiently small positive
displacement from the actual Tribonacci parameter. -/
theorem near_rho : ∃δ0:ℝ, 0<δ0 ∧ δ0<1 ∧ ∀δ:ℝ, 0<δ→δ<δ0→
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      diamondSize (run (TribonacciParameter.rho-δ) (1,1) ds)<1-gamma ∧
      FiniteJetPerturbation.PrefixBound (TribonacciParameter.rho-δ) 100000000 ds ∧
      (ds.length:ℝ)≤Real.log (((9/80)*TribonacciParameter.rho^3)/δ)/
        Real.log TribonacciParameter.rho+6 ∧
      TribonacciParameter.rho^ds.length≤((9/80)*TribonacciParameter.rho^9)/δ := by
  let r := TribonacciParameter.rho
  obtain ⟨hrl,hrh,hr⟩ := TribonacciParameter.rho_spec
  have hr1 : 1<r := TribonacciParameter.rho_bounds.2.2.1
  have hcut : (HeightTwoFiniteEntry.rightEndpoint:ℝ)<r := by
    have hh : (HeightTwoFiniteEntry.rightEndpoint:ℝ)<(rhoLo:ℝ) := by
      norm_num [HeightTwoFiniteEntry.rightEndpoint,rhoLo]
    exact lt_of_lt_of_le hh hrl
  let δ0 := min (9/80) (r-(HeightTwoFiniteEntry.rightEndpoint:ℝ))
  have hδ0 : 0<δ0 := lt_min (by norm_num) (sub_pos.mpr hcut)
  refine ⟨δ0,hδ0,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro δ hd hd0
  have hdA : δ<9/80 := lt_of_lt_of_le hd0 (min_le_left _ _)
  have hdcut : δ<r-(HeightTwoFiniteEntry.rightEndpoint:ℝ) := lt_of_lt_of_le hd0 (min_le_right _ _)
  obtain ⟨m,ht0,ht1,_⟩ := exists_entry_scale (A:=9/80) hr1
    (by linarith : r-9/80≤r-δ) (by linarith : r-δ<r)
  have hm : 9≤m := large_scale hrl hrh (by linarith : r-δ<r)
    (by linarith : (HeightTwoFiniteEntry.rightEndpoint:ℝ)<r-δ) ht0
  obtain ⟨ds,ha,he,hb,hl,hp⟩ := at_scale hr hrl hrh (by linarith : r-δ<r) hm ht0 ht1
  refine ⟨ds,ha,he,hb,?_,?_⟩
  · simpa only [sub_sub_cancel,r] using hl
  · simpa only [sub_sub_cancel,r] using hp

end ArithmeticTopology.HeightTwoControlledEntry
#print axioms ArithmeticTopology.HeightTwoControlledEntry.scale_power_bound
#print axioms ArithmeticTopology.HeightTwoControlledEntry.at_scale
#print axioms ArithmeticTopology.HeightTwoControlledEntry.near_rho
