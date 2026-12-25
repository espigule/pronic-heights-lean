import ArithmeticTopology.HeightTwoAllScaleTransfer
import ArithmeticTopology.HeightTwoDiamondTransfer

noncomputable section
namespace ArithmeticTopology.HeightTwoLiteralPhase
open CentralWords HeightTwoPhaseDynamics HeightTwoPhaseFunctions HeightTwoPhaseScale
open HeightTwoPhaseApproximation HeightTwoErrorBudget HeightTwoSuffixBounds
open HeightTwoSuffixParameters HeightTwoDiamondTransfer

open HeightTwoAllScaleTransfer

theorem all_scale_error {r x : ℝ} (hr : cubic r=0)
    (hr0 : 183/100≤r) (hr1 : r≤46/25) (hxr : x≤r)
    {m : ℕ} (hm : 9≤m) (ht0 : 9/80≤phase r x m)
    (ht1 : phase r x m≤(9/80)*r^3) {ds : List ℤ}
    (hds : ds∈suffixes) (hlen : ds.length≤6) :
    diamondSize (run x (1,1) (entryWord m++ds) -
      run r (limitingPV r (phase r x m)) ds) < 9/2000 := by
  have hx0 : 9/5≤x := parameter_lower hr0 hxr (by omega) ht1
  have hx : 0≤x := by linarith
  have hrpos : 0≤r := by linarith
  have heps : 0≤r-x := sub_nonneg.mpr hxr
  have hm0 : 0≤(m:ℝ) := Nat.cast_nonneg m
  have hE : 0≤rawError r x m := by dsimp [rawError]; positivity
  have hlim := limiting_at_root (t:=phase r x m) hr (by linarith : 1<r)
  obtain ⟨hV,hS⟩ := prefix_approximation hr hr0 hx0 hxr hr1 m
  have hV' : |(sv (run x (1,1) (entryWord m))).2-
      (sv (limitingPV r (phase r x m))).2|≤rawError r x m := by
    simpa only [hlim,sv] using hV
  have hS' : |(sv (run x (1,1) (entryWord m))).1-
      (sv (limitingPV r (phase r x m))).1|≤rawError r x m := by
    simpa only [hlim,sv,add_sub_assoc] using hS
  obtain ⟨hsS,hsV⟩ := short_state_bound hx (le_trans hxr hr1) hE hlen hS' hV'
  obtain ⟨hlS,hlV⟩ := limiting_bounds hr0 hr1 (by linarith : 0≤phase r x m) ht1
  obtain ⟨hpS,hpV⟩ := parameter_bound hx hxr hr1 hlS hlV hds
  rw [runSV_of_sv,runSV_of_sv] at hsS hsV
  rw [runSV_of_sv,runSV_of_sv] at hpS hpV
  have htotS : |(sv (run x (run x (1,1) (entryWord m)) ds)).1-
      (sv (run r (limitingPV r (phase r x m)) ds)).1|≤505*rawError r x m+22000*(r-x) := by
    have ha := abs_sub_le ((sv (run x (run x (1,1) (entryWord m)) ds)).1)
      ((sv (run x (limitingPV r (phase r x m)) ds)).1)
      ((sv (run r (limitingPV r (phase r x m)) ds)).1)
    linarith
  have htotV : |(sv (run x (run x (1,1) (entryWord m)) ds)).2-
      (sv (run r (limitingPV r (phase r x m)) ds)).2|≤505*rawError r x m+22000*(r-x) := by
    have ha := abs_sub_le ((sv (run x (run x (1,1) (entryWord m)) ds)).2)
      ((sv (run x (limitingPV r (phase r x m)) ds)).2)
      ((sv (run r (limitingPV r (phase r x m)) ds)).2)
    linarith
  have hdiffS : |(sv (run x (1,1) (entryWord m++ds) - run r (limitingPV r (phase r x m)) ds)).1-(sv (0,0)).1| ≤
      505*rawError r x m+22000*(r-x) := by
    simpa only [run_append,sv,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,add_zero,sub_zero,
      show ∀a b c d:ℝ,(a-c)+(b-d)=(a+b)-(c+d) by intros;ring] using htotS
  have hdiffV : |(sv (run x (1,1) (entryWord m++ds) - run r (limitingPV r (phase r x m)) ds)).2-(sv (0,0)).2| ≤
      505*rawError r x m+22000*(r-x) := by
    simpa only [run_append,sv,Prod.snd_sub,Prod.snd_zero,sub_zero] using htotV
  have hpert := diamondSize_perturbation hdiffS hdiffV
  have hbudget := suffix_error_budget hr0 hr1 hxr hm ht1
  norm_num [diamondSize] at hpert
  exact hpert.trans_lt hbudget

end ArithmeticTopology.HeightTwoLiteralPhase
#print axioms ArithmeticTopology.HeightTwoLiteralPhase.all_scale_error
