import ArithmeticTopology.HeightTwoWordParameterBound

noncomputable section
namespace ArithmeticTopology.HeightTwoEntryLowerBound
open CentralWords HeightTwoDiamondTransfer HeightTwoWordParameterBound HeightTwoPhaseFunctions HeightTwoSuffixBounds

theorem size_parameter_bound {r x : ℝ} (hr : 5/3≤r) (hx : 0≤x) (hxr : x≤r)
    (ds : List ℤ) (hadm : HeightTwoDiamond.Admissible ds) (hlen : 1≤ds.length) :
    diamondSize (run r (1,1) ds)≤diamondSize (run x (1,1) ds)+
      20*(r-x)*(ds.length:ℝ)^2*r^ds.length := by
  obtain ⟨hp,hv⟩ := parameter_bounds hr hx hxr ds hadm
  have hd : 0≤r-x := by linarith
  have hr0 : 0≤r := by linarith
  have hk : (1:ℝ)≤ds.length := by exact_mod_cast hlen
  have hk2 : (ds.length:ℝ)≤(ds.length:ℝ)^2 := by nlinarith
  have hp' : |(run r (1,1) ds).1-(run x (1,1) ds).1|≤4*(r-x)*(ds.length:ℝ)^2*r^ds.length := by
    rw [abs_sub_comm]
    exact hp.trans (by gcongr)
  have hv' : |(run r (1,1) ds).2-(run x (1,1) ds).2|≤8*(r-x)*(ds.length:ℝ)^2*r^ds.length := by
    rwa [abs_sub_comm]
  have hs : |(sv (run r (1,1) ds)).1-(sv (run x (1,1) ds)).1|≤
      12*(r-x)*(ds.length:ℝ)^2*r^ds.length := by
    dsimp only [sv]
    have he : (run r (1,1) ds).1+(run r (1,1) ds).2-
        ((run x (1,1) ds).1+(run x (1,1) ds).2)=
        ((run r (1,1) ds).1-(run x (1,1) ds).1)+
        ((run r (1,1) ds).2-(run x (1,1) ds).2) := by ring
    rw [he]
    have ha := (abs_add _ _).trans (add_le_add hp' hv')
    nlinarith only [ha]
  have hv'' : |(sv (run r (1,1) ds)).2-(sv (run x (1,1) ds)).2|≤
      12*(r-x)*(ds.length:ℝ)^2*r^ds.length := by
    dsimp only [sv]
    have h0 : 0≤(r-x)*(ds.length:ℝ)^2*r^ds.length := by positivity
    nlinarith only [hv',h0]
  have hb := diamondSize_perturbation hs hv''
  have h0 : 0≤(r-x)*(ds.length:ℝ)^2*r^ds.length := by positivity
  nlinarith only [hb,h0]

/-- An endpoint buffer forces a quantitative lower bound for any entering
word. The buffer is an explicit premise, to be supplied by strict returns. -/
theorem lower_bound_of_gap {r x eps : ℝ} (hr : 5/3≤r) (hx : 0≤x) (hxr : x<r)
    (heps : 0<eps) (ds : List ℤ) (hadm : HeightTwoDiamond.Admissible ds)
    (hentry : diamondSize (run x (1,1) ds)≤1)
    (hgap : 1+eps≤diamondSize (run r (1,1) ds)) :
    (ds.length:ℝ)*Real.log r≥Real.log (1/(r-x))-2*Real.log (ds.length:ℝ)-Real.log (20/eps) := by
  have hlen : 1≤ds.length := by
    by_contra hn
    have he : ds=[] := List.length_eq_zero_iff.mp (by omega)
    subst ds
    norm_num [run,diamondSize,abs_div] at hentry
  have hk : (0:ℝ)<ds.length := by exact_mod_cast hlen
  have hd : 0<r-x := sub_pos.mpr hxr
  have hr0 : 0<r := by linarith
  have hb := size_parameter_bound hr hx hxr.le ds hadm hlen
  have hprod : eps≤20*(r-x)*(ds.length:ℝ)^2*r^ds.length := by linarith
  have hlog := Real.log_le_log heps hprod
  have hid : Real.log (20*(r-x)*(ds.length:ℝ)^2*r^ds.length)=
      Real.log 20+Real.log (r-x)+2*Real.log (ds.length:ℝ)+(ds.length:ℝ)*Real.log r := by
    rw [Real.log_mul (by positivity : 20*(r-x)*(ds.length:ℝ)^2≠0) (pow_ne_zero _ hr0.ne'),
      Real.log_mul (by positivity : 20*(r-x)≠0) (pow_ne_zero _ hk.ne'),
      Real.log_mul (by norm_num : (20:ℝ)≠0) hd.ne',Real.log_pow,Real.log_pow]
    norm_num
  rw [hid] at hlog
  rw [Real.log_div one_ne_zero hd.ne',Real.log_one,Real.log_div (by norm_num : (20:ℝ)≠0) heps.ne']
  linarith

end ArithmeticTopology.HeightTwoEntryLowerBound
#print axioms ArithmeticTopology.HeightTwoEntryLowerBound.size_parameter_bound
#print axioms ArithmeticTopology.HeightTwoEntryLowerBound.lower_bound_of_gap
