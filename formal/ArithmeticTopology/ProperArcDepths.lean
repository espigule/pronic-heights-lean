import ArithmeticTopology.BarrierFamilies
import ArithmeticTopology.UniformEscapeDepths
import ArithmeticTopology.ProperUniformPrefix
import ArithmeticTopology.ProperUniformA
import ArithmeticTopology.ProperUniformB
import ArithmeticTopology.ProperUniformC
import ArithmeticTopology.ProperUniformD
import ArithmeticTopology.ProperUniformE
import ArithmeticTopology.ProperUniformStructure
import ArithmeticTopology.ProperFixedA
import ArithmeticTopology.ProperFixedB
import ArithmeticTopology.ProperFixedC
import ArithmeticTopology.ProperFixedD
import ArithmeticTopology.ProperFixedE
import ArithmeticTopology.ProperFixedStructure

/-! The exact numerical guards exclude the actual core on every proper arc. -/
noncomputable section
namespace ArithmeticTopology.ProperArcDepths
open BarrierFamilies CorePrefixExclusion UniformEscapeDepths.Proper
open ProperUniformModel ProperUniformArcs ProperUniformGuards ProperUniformPrefix

private theorem chart_gt_one {p v : ℝ} (hp : 5≤p) (hv : 0≤v) :
    1<chartX p v := by
  have hp0 : 0<p := by linarith
  have hi : 1/(2*p)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hn : 0≤v/p^3 := by positivity
  dsimp [chartX]
  linarith

private theorem upper_gt_one {p T : ℝ} (hp : 6≤p) (hT : 0≤T) :
    1<upperGraph p T := by
  have hp0 : 0<p := by linarith
  have hi : 1/(2*p)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hk := uniform_positive_k hp
  have hn : 0≤T/p := by positivity
  have hkn : 0≤kappa p/p^3 := by positivity
  dsimp [upperGraph]
  linarith

private theorem uniform_height {p : ℤ} (hp : 6≤p) :
    ∃ h : ℕ, 1≤h ∧ (h:ℤ)=p^2-p-1 ∧ (h:ℝ)=Q (p:ℝ) := by
  have hpos : 1≤p^2-p-1 := by nlinarith [sq_nonneg (p-3)]
  refine ⟨(p^2-p-1).toNat,?_,?_,?_⟩
  · omega
  · exact Int.toNat_of_nonneg (by omega)
  · have hi : (((p^2-p-1).toNat:ℕ):ℤ)=p^2-p-1 := Int.toNat_of_nonneg (by omega)
    have hr := congrArg (fun k : ℤ => (k:ℝ)) hi
    simpa [Q] using hr

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem uniform_A_depth {p : ℤ} (hp : 6≤p) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=uniformAX p t) (hT : c.im^2=t/(p:ℝ)^2) :
    CertifiedDepth (p^2-p-1).toNat 6 c := by
  have hpR : (6:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hc : 1<c.re := by
    rw [hx]
    apply chart_gt_one (by linarith : (5:ℝ)≤p)
    positivity
  obtain ⟨h,hh,hZ,hQ⟩ := uniform_height hp
  have he : Escapes h c 4 (2*c.re,1) := by
    apply lower_connector_escape hh hc hQ
    · simpa only [hx,hT,uniformAR] using uniform_A_first_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformAR] using uniform_A_first_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformAR] using uniform_A_second_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformAR] using uniform_A_second_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformAR] using uniform_A_third_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformAR] using uniform_A_third_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformAR] using uniform_A_fourth_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformAR] using uniform_A_fourth_reject hpR ht0 ht1
  have hN : h=(p^2-p-1).toNat := by omega
  exact certified_of_escape (by norm_num) hc (hN ▸ he)

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem uniform_B_depth {p : ℤ} (hp : 6≤p) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=uniformBX p t) (hT : c.im^2=1/(p:ℝ)^2) :
    CertifiedDepth (p^2-p-1).toNat 6 c := by
  have hpR : (6:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hc : 1<c.re := by
    rw [hx]
    apply chart_gt_one (by linarith : (5:ℝ)≤p)
    have hk := uniform_connector_order hpR
    positivity
  obtain ⟨h,hh,hZ,hQ⟩ := uniform_height hp
  have he : Escapes h c 4 (2*c.re,1) := by
    apply lower_connector_escape hh hc hQ
    · simpa only [hx,hT,uniformBR] using uniform_B_first_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformBR] using uniform_B_first_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformBR] using uniform_B_second_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformBR] using uniform_B_second_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformBR] using uniform_B_third_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformBR] using uniform_B_third_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformBR] using uniform_B_fourth_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformBR] using uniform_B_fourth_reject hpR ht0 ht1
  have hN : h=(p^2-p-1).toNat := by omega
  exact certified_of_escape (by norm_num) hc (hN ▸ he)

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem uniform_C_depth {p : ℤ} (hp : 6≤p) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=uniformCX p t) (hT : c.im^2=1/(p:ℝ)^2+(1-13/(4*(p:ℝ))-1/(p:ℝ)^2)*t) :
    CertifiedDepth (p^2-p-1).toNat 6 c := by
  have hpR : (6:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hc : 1<c.re := by
    rw [hx]
    apply upper_gt_one hpR
    rw [← hT]
    exact sq_nonneg c.im
  obtain ⟨h,hh,hZ,hQ⟩ := uniform_height hp
  have he : Escapes h c 3 (2*c.re,1) := by
    apply upper_C_escape hh hc hQ
    · simpa only [hx,hT,uniformCR] using uniform_C_first_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformCR] using uniform_C_first_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformCR] using uniform_C_second_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformCR] using uniform_C_second_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformCR] using uniform_C_third_lower_plus_one hpR ht0 ht1
    · simpa only [hx,hT,uniformCR] using uniform_C_third_larger_reject hpR ht0 ht1
  have hN : h=(p^2-p-1).toNat := by omega
  exact certified_of_escape (by norm_num) hc (hN ▸ he)

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem uniform_D_depth {p : ℤ} (hp : 6≤p) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=uniformDX p t) (hT : c.im^2=1-13*t/(4*(p:ℝ))) :
    CertifiedDepth (p^2-p-1).toNat 6 c := by
  have hpR : (6:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hc : 1<c.re := by
    rw [hx]
    apply upper_gt_one hpR
    rw [← hT]
    exact sq_nonneg c.im
  obtain ⟨h,hh,hZ,hQ⟩ := uniform_height hp
  have he : Escapes h c 3 (2*c.re,1) := by
    apply upper_D_escape hh hc hQ
    · simpa only [hx,hT,uniformDR] using uniform_D_first_lower hpR ht0 ht1
    · simpa only [hx,hT,uniformDR] using uniform_D_first_larger_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformDR] using uniform_D_second_lower_plus_one hpR ht0 ht1
    · simpa only [hx,hT,uniformDR] using uniform_D_second_plus_any_third_reject hpR ht0 ht1
    · simpa only [hx,hT,uniformDR] using uniform_D_monotonicity_d2 hpR ht0 ht1
  have hN : h=(p^2-p-1).toNat := by omega
  exact certified_of_escape (by norm_num) hc (hN ▸ he)

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem uniform_E_depth {p : ℤ} (hp : 6≤p) {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=uniformEX p t) (hT : c.im^2=1+((p:ℝ)/2-1)*t) :
    CertifiedDepth (p^2-p-1).toNat 6 c := by
  have hpR : (6:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hc : 1<c.re := by
    rw [hx]
    apply upper_gt_one hpR
    rw [← hT]
    exact sq_nonneg c.im
  obtain ⟨h,hh,hZ,hQ⟩ := uniform_height hp
  have he : Escapes h c 1 (2*c.re,1) := by
    apply upper_E_escape hh hc hQ
    · simpa only [hx,hT,uniformER] using uniform_E_first_lower_plus_one hpR ht0 ht1
    · simpa only [hx,hT,uniformER] using uniform_E_first_larger_reject hpR ht0 ht1
  have hN : h=(p^2-p-1).toNat := by omega
  exact certified_of_escape (by norm_num) hc (hN ▸ he)

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem fixed_A_depth {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=fixedAX t) (hT : c.im^2=t/25) :
    CertifiedDepth 19 6 c := by
  have hc : 1<c.re := by
    rw [hx]
    apply chart_gt_one (by norm_num : (5:ℝ)≤5)
    positivity
  apply certified_of_escape (show 4≤6 by norm_num) hc
  apply lower_connector_escape (by norm_num : 1≤(19:ℕ)) hc (by norm_num [Q] : (19:ℝ)=Q (5:ℝ))
  · simpa only [hx,hT,fixedAR] using fixed_A_first_lower ht0 ht1
  · simpa only [hx,hT,fixedAR] using fixed_A_first_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedAR] using fixed_A_second_lower ht0 ht1
  · simpa only [hx,hT,fixedAR] using fixed_A_second_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedAR] using fixed_A_third_lower ht0 ht1
  · simpa only [hx,hT,fixedAR] using fixed_A_third_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedAR] using fixed_A_fourth_lower ht0 ht1
  · simpa only [hx,hT,fixedAR] using fixed_A_fourth_reject ht0 ht1

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem fixed_B_depth {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=fixedBX t) (hT : c.im^2=1/25) :
    CertifiedDepth 19 6 c := by
  have hc : 1<c.re := by
    rw [hx]
    apply chart_gt_one (by norm_num : (5:ℝ)≤5)
    positivity
  apply certified_of_escape (show 4≤6 by norm_num) hc
  apply lower_connector_escape (by norm_num : 1≤(19:ℕ)) hc (by norm_num [Q] : (19:ℝ)=Q (5:ℝ))
  · simpa only [hx,hT,fixedBR] using fixed_B_first_lower ht0 ht1
  · simpa only [hx,hT,fixedBR] using fixed_B_first_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedBR] using fixed_B_second_lower ht0 ht1
  · simpa only [hx,hT,fixedBR] using fixed_B_second_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedBR] using fixed_B_third_lower ht0 ht1
  · simpa only [hx,hT,fixedBR] using fixed_B_third_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedBR] using fixed_B_fourth_lower ht0 ht1
  · simpa only [hx,hT,fixedBR] using fixed_B_fourth_reject ht0 ht1

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem fixed_C_depth {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=fixedCX t) (hT : c.im^2=1/25+1051/2500*t) :
    CertifiedDepth 19 6 c := by
  have hc : 1<c.re := by
    rw [hx]
    unfold fixedCX
    rw [← hT]
    nlinarith [sq_nonneg c.im]
  apply certified_of_escape (show 3≤6 by norm_num) hc
  apply upper_C_escape (by norm_num : 1≤(19:ℕ)) hc (by norm_num [Q] : (19:ℝ)=Q (5:ℝ))
  · simpa only [hx,hT,fixedCR] using fixed_C_first_lower ht0 ht1
  · simpa only [hx,hT,fixedCR] using fixed_C_first_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedCR] using fixed_C_second_lower ht0 ht1
  · simpa only [hx,hT,fixedCR] using fixed_C_second_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedCR] using fixed_C_third_lower_plus_one ht0 ht1
  · simpa only [hx,hT,fixedCR] using fixed_C_third_larger_reject ht0 ht1

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem fixed_D_depth {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=fixedDX t) (hT : c.im^2=1-1349/2500*t) :
    CertifiedDepth 19 6 c := by
  have hc : 1<c.re := by
    rw [hx]
    unfold fixedDX
    rw [← hT]
    nlinarith [sq_nonneg c.im]
  apply certified_of_escape (show 3≤6 by norm_num) hc
  apply upper_D_escape (by norm_num : 1≤(19:ℕ)) hc (by norm_num [Q] : (19:ℝ)=Q (5:ℝ))
  · simpa only [hx,hT,fixedDR] using fixed_D_first_lower ht0 ht1
  · simpa only [hx,hT,fixedDR] using fixed_D_first_larger_reject ht0 ht1
  · simpa only [hx,hT,fixedDR] using fixed_D_second_lower_plus_one ht0 ht1
  · simpa only [hx,hT,fixedDR] using fixed_D_second_plus_any_third_reject ht0 ht1
  · simpa only [hx,hT,fixedDR] using fixed_D_monotonicity_d2 ht0 ht1

/-- Exclusion includes every real endpoint and both imaginary signs. -/
theorem fixed_E_depth {t : ℝ} (ht0 : 0≤t) (ht1 : t≤1)
    {c : ℂ} (hx : c.re=fixedEX t) (hT : c.im^2=1+3/2*t) :
    CertifiedDepth 19 6 c := by
  have hc : 1<c.re := by
    rw [hx]
    unfold fixedEX
    rw [← hT]
    nlinarith [sq_nonneg c.im]
  apply certified_of_escape (show 1≤6 by norm_num) hc
  apply upper_E_escape (by norm_num : 1≤(19:ℕ)) hc (by norm_num [Q] : (19:ℝ)=Q (5:ℝ))
  · simpa only [hx,hT,fixedER] using fixed_E_first_lower_plus_one ht0 ht1
  · simpa only [hx,hT,fixedER] using fixed_E_first_larger_reject ht0 ht1

end ArithmeticTopology.ProperArcDepths
#print axioms ArithmeticTopology.ProperArcDepths.uniform_A_depth
#print axioms ArithmeticTopology.ProperArcDepths.uniform_B_depth
#print axioms ArithmeticTopology.ProperArcDepths.uniform_C_depth
#print axioms ArithmeticTopology.ProperArcDepths.uniform_D_depth
#print axioms ArithmeticTopology.ProperArcDepths.uniform_E_depth
#print axioms ArithmeticTopology.ProperArcDepths.fixed_A_depth
#print axioms ArithmeticTopology.ProperArcDepths.fixed_B_depth
#print axioms ArithmeticTopology.ProperArcDepths.fixed_C_depth
#print axioms ArithmeticTopology.ProperArcDepths.fixed_D_depth
#print axioms ArithmeticTopology.ProperArcDepths.fixed_E_depth
