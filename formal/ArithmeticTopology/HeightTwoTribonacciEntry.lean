import ArithmeticTopology.HeightTwoAllScaleTransfer
import ArithmeticTopology.HeightTwoFiniteEntry
import ArithmeticTopology.HeightTwoLimitCover

noncomputable section
namespace ArithmeticTopology.HeightTwoTribonacciEntry
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseScale HeightTwoLimitChecker
open HeightTwoDiamondTransfer HeightTwoAllScaleTransfer

theorem tail_join {r : ℝ} (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ)) :
    r-(9/80)/r^27≤(HeightTwoFiniteEntry.rightEndpoint:ℝ) := by
  have hr : 0<r := by
    have hh : (0:ℝ)<(rhoLo:ℝ) := by norm_num [rhoLo]
    linarith
  have hp : r^27≤(rhoHi:ℝ)^27 := pow_le_pow_left₀ hr.le hrh 27
  have hdiv : (9/80:ℝ)/(rhoHi:ℝ)^27≤(9/80:ℝ)/r^27 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hr 27) hp
  have hend : (rhoHi:ℝ)-(9/80:ℝ)/(rhoHi:ℝ)^27≤(HeightTwoFiniteEntry.rightEndpoint:ℝ) := by
    norm_num [rhoHi,HeightTwoFiniteEntry.rightEndpoint]
  linarith

theorem large_scale {r x : ℝ} (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ))
    (hx : x<r) (hcut : (HeightTwoFiniteEntry.rightEndpoint:ℝ)<x)
    {m : ℕ} (hphase : 9/80≤phase r x m) : 9≤m := by
  by_contra hn
  have hm : m≤8 := by omega
  have hr1 : 1≤r := by
    have hh : (1:ℝ)≤(rhoLo:ℝ) := by norm_num [rhoLo]
    linarith
  have hr : 0<r := by linarith
  have hp : r^(3*m+3)≤r^27 := pow_le_pow_right₀ hr1 (by omega)
  have hmul := mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hx.le)
  have hle : (9/80)/r^27≤r-x := (div_le_iff₀ (pow_pos hr 27)).mpr (by
    dsimp [phase] at hphase
    nlinarith)
  have hj := tail_join hrl hrh
  linarith

theorem entry {r x : ℝ} (hr : cubic r=0)
    (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ))
    (hx0 : 433/250≤x) (hx1 : x<r) :
    ∃ds:List ℤ, HeightTwoDiamond.Admissible ds ∧
      HeightTwoDiamond.diamond (run x (1,1) ds) := by
  by_cases hfinite : x≤(HeightTwoFiniteEntry.rightEndpoint:ℝ)
  · apply HeightTwoFiniteEntry.finite_entry _ hfinite
    have hl : (HeightTwoFiniteEntry.leftEndpoint:ℝ)≤433/250 := by
      norm_num [HeightTwoFiniteEntry.leftEndpoint]
    exact le_trans hl hx0
  have hr0 : 183/100≤r := by
    have hh : (183/100:ℝ)≤(rhoLo:ℝ) := by norm_num [rhoLo]
    exact le_trans hh hrl
  have hr1 : r≤46/25 := by
    have hh : (rhoHi:ℝ)≤(46/25:ℝ) := by norm_num [rhoHi]
    exact le_trans hrh hh
  obtain ⟨m,hmlo,hmhi,_⟩ := exists_entry_scale (A:=9/80)
    (by linarith : 1<r) (by linarith : r-9/80≤x) hx1
  have hm : 9≤m := large_scale hrl hrh hx1 (lt_of_not_ge hfinite) hmlo
  obtain ⟨ds,hds,hadm,hlen,hmargin⟩ := HeightTwoLimitCover.phase_cover hrl hrh hmlo hmhi
  refine ⟨entryWord m++ds,?_,?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with ha|hb
    · exact prefix_admissible m d ha
    · exact hadm d hb
  · refine all_scale_transfer hr hr0 hr1 hx1.le hm hmlo hmhi (ds:=ds) ?_ hlen ?_
    · simpa only [HeightTwoLimitCover.suffixes,HeightTwoSuffixParameters.suffixes,
        HeightTwoSuffixParameters.word0,HeightTwoSuffixParameters.word1,
        HeightTwoSuffixParameters.word2,HeightTwoSuffixParameters.word3,
        HeightTwoSuffixParameters.word4,HeightTwoSuffixParameters.word5,
        HeightTwoSuffixParameters.word6,HeightTwoSuffixParameters.word7] using hds
    · simpa [HeightTwoLimitChecker.norm,HeightTwoLimitChecker.limitingState,
        HeightTwoDiamondTransfer.diamondSize,HeightTwoDiamondTransfer.limitingPV,
        HeightTwoPhaseFunctions.phaseConstant,HeightTwoDiamond.coord,mu,
        div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using hmargin

theorem entry_nonempty {r x : ℝ} (hr : cubic r=0)
    (hrl : (rhoLo:ℝ)≤r) (hrh : r≤(rhoHi:ℝ))
    (hx0 : 433/250≤x) (hx1 : x<r) :
    ∃ds:List ℤ, ds≠[] ∧ HeightTwoDiamond.Admissible ds ∧
      HeightTwoDiamond.diamond (run x (1,1) ds) := by
  obtain ⟨ds,ha,hd⟩ := entry hr hrl hrh hx0 hx1
  refine ⟨ds,?_,ha,hd⟩
  intro he
  subst ds
  norm_num [run,HeightTwoDiamond.diamond,HeightTwoDiamond.coord,abs_div] at hd

end ArithmeticTopology.HeightTwoTribonacciEntry
