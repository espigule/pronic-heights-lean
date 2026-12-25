import ArithmeticTopology.HeightTwoStrictEntryMargin
import ArithmeticTopology.HeightTwoTribonacciEntry
import ArithmeticTopology.TribonacciParameter
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace ArithmeticTopology.HeightTwoQuantitativeEntry
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseScale HeightTwoLimitChecker
open HeightTwoDiamondTransfer HeightTwoStrictEntryMargin HeightTwoTribonacciEntry

def gamma : ℝ := 223/46500-9/2000

theorem gamma_pos : 0<gamma := by norm_num [gamma]

theorem entryWord_length (m : ℕ) : (entryWord m).length=3*m+3 := by
  have hb : ∀n:ℕ,(blocks n).length=3*n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [blocks,List.length_append,List.length_cons,List.length_nil,ih]; omega
  simp only [entryWord,List.length_append,List.length_cons,List.length_nil,hb]
  omega

theorem scale_length_bound {r x : ℝ} (hr : 1<r) (hx : x<r)
    {m : ℕ} (ht : phase r x m≤(9/80)*r^3) {ds : List ℤ} (hlen : ds.length≤6) :
    ((entryWord m++ds).length:ℝ)≤Real.log (((9/80)*r^3)/(r-x))/Real.log r+6 := by
  have hd : 0<r-x := sub_pos.mpr hx
  have hr0 : 0<r := by linarith
  have hlr : 0<Real.log r := Real.log_pos hr
  have hp : r^(3*m+3)≤((9/80)*r^3)/(r-x) := (le_div_iff₀ hd).mpr (by
    dsimp [phase] at ht
    nlinarith only [ht])
  have he := Real.log_le_log (pow_pos hr0 (3*m+3)) hp
  rw [Real.log_pow] at he
  have hm : ((3*m+3:ℕ):ℝ)≤Real.log (((9/80)*r^3)/(r-x))/Real.log r :=
    (le_div_iff₀ hlr).mpr he
  have hlenR : (ds.length:ℝ)≤6 := by exact_mod_cast hlen
  rw [List.length_append,entryWord_length,Nat.cast_add]
  linarith

/-- A legal finite word enters the fixed diamond with an explicit uniform
strict margin and the stated logarithmic length at every sufficiently deep scale. -/
theorem entry_at_scale {r x : ℝ} (hr : cubic r=0)
    (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ)) (hx : x<r)
    {m : ℕ} (hm : 9≤m) (ht0 : 9/80≤phase r x m)
    (ht1 : phase r x m≤(9/80)*r^3) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      diamondSize (run x (1,1) ds)<1-gamma ∧
      (ds.length:ℝ)≤Real.log (((9/80)*r^3)/(r-x))/Real.log r+6 := by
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
  refine ⟨entryWord m++ds,?_,?_,scale_length_bound (by linarith) hx ht1 hlen⟩
  · intro d hd
    rcases List.mem_append.mp hd with ha|hb
    · exact prefix_admissible m d ha
    · exact hadm d hb
  · change diamondSize (run x (1,1) (entryWord m++ds))<1-(223/46500-9/2000)
    linarith

/-- The explicit upper entry-length bound concerns the actual Tribonacci
parameter and actual height-two integer words. -/
theorem near_rho_entry : ∃δ0:ℝ, 0<δ0 ∧ δ0<1 ∧ ∀δ:ℝ, 0<δ→δ<δ0→
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      diamondSize (run (TribonacciParameter.rho-δ) (1,1) ds)<1-gamma ∧
      (ds.length:ℝ)≤Real.log (((9/80)*TribonacciParameter.rho^3)/δ)/
        Real.log TribonacciParameter.rho+6 := by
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
  obtain ⟨ds,ha,he,hl⟩ := entry_at_scale hr hrl hrh (by linarith : r-δ<r) hm ht0 ht1
  refine ⟨ds,ha,he,?_⟩
  simpa only [sub_sub_cancel,r] using hl

end ArithmeticTopology.HeightTwoQuantitativeEntry
#print axioms ArithmeticTopology.HeightTwoQuantitativeEntry.gamma_pos
#print axioms ArithmeticTopology.HeightTwoQuantitativeEntry.entryWord_length
#print axioms ArithmeticTopology.HeightTwoQuantitativeEntry.scale_length_bound
#print axioms ArithmeticTopology.HeightTwoQuantitativeEntry.entry_at_scale
#print axioms ArithmeticTopology.HeightTwoQuantitativeEntry.near_rho_entry
