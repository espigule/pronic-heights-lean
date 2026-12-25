import ArithmeticTopology.ProperShapeGeometry
import ArithmeticTopology.ProperArcDepths
import ArithmeticTopology.DepthHeightMonotonicity
import ArithmeticTopology.ProperArcExclusions
import ArithmeticTopology.ProperUniformStructure

/-! Actual uniform and fixed proper separator families. -/
noncomputable section
namespace ArithmeticTopology.ProperShapeSeparators
open BarrierFamilies DepthHeightMonotonicity ProperArcDepths
open ProperCurveCover ProperUniformArcs ProperUniformModel ProperArcExclusions

/-- The entire uniform upper block has an actual core separator. -/
theorem uniform_separator {p h : ℤ} (hp : 6≤p)
    (hl : p^2-2*p+2≤h) (hu : h≤p^2-p-1) : RightShapeArcs.HasRightArcsWith h 5 (CertifiedDepth h.toNat 6) := by
  have hpr : (6:ℝ)≤p := by exact_mod_cast hp
  have hp5 : (5:ℝ)≤p := by linarith
  have hp0 : (0:ℝ)<p := by linarith
  have hpn : (p:ℝ)≠0 := ne_of_gt hp0
  have hkb := ProperUniformGeometry.kappa_bounds hp5
  have ho := ProperUniformGeometry.connector_order hp5
  have hc : join p<1-(13/4)/(p:ℝ) := by
    have he : (1-(13/4)/(p:ℝ)-join p)*(p:ℝ)^2=(p:ℝ)^2-13/4*p-1 := by
      unfold join
      field_simp
      ring
    have hh := ProperUniformGuards.uniform_interval_order hpr
    have hps : (0:ℝ)<(p:ℝ)^2 := by positivity
    nlinarith
  apply ProperShapeGeometry.of_five_arcs (p:=p) (h:=h) (by omega) hl hu
    (a:=3/2) (b:=1/(4*(p:ℝ))) (k:=kappa p) (g:=13/4)
    (by norm_num) (by positivity) hkb.1.le hkb.2.le (by linarith) (by norm_num) hc
  · intro t ht c hx hT
    constructor
    · intro hm
      apply uniform_A_excluded hp ht.1 ht.2 _ hT (coreClosure_mono hu hm)
      rw [hx]
      unfold lower uniformAX chartX
      field_simp
      ring
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply uniform_A_depth hp ht.1 ht.2 _ hT
      rw [hx]
      unfold lower uniformAX chartX
      field_simp
      ring

  · intro t ht c hx hT
    constructor
    · intro hm
      apply uniform_B_excluded hp ht.1 ht.2 _ hT (coreClosure_mono hu hm)
      rw [hx]
      unfold lower upper join uniformBX chartX
      field_simp
      ring
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply uniform_B_depth hp ht.1 ht.2 _ hT
      rw [hx]
      unfold lower upper join uniformBX chartX
      field_simp
      ring

  · intro t ht c hx hT
    constructor
    · intro hm
      apply uniform_C_excluded hp ht.1 ht.2 _ _ (coreClosure_mono hu hm)
      · rw [hx]
        unfold upper join uniformCX upperGraph
        field_simp
      · rw [hT]
        unfold join
        field_simp
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply uniform_C_depth hp ht.1 ht.2 _ _
      · rw [hx]
        unfold upper join uniformCX upperGraph
        field_simp
      · rw [hT]
        unfold join
        field_simp

  · intro t ht c hx hT
    constructor
    · intro hm
      apply uniform_D_excluded hp ht.1 ht.2 _ _ (coreClosure_mono hu hm)
      · rw [hx]
        unfold upper uniformDX upperGraph
        field_simp
      · rw [hT]
        field_simp
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply uniform_D_depth hp ht.1 ht.2 _ _
      · rw [hx]
        unfold upper uniformDX upperGraph
        field_simp
      · rw [hT]
        field_simp

  · intro t ht c hx hT
    constructor
    · intro hm
      apply uniform_E_excluded hp ht.1 ht.2 _ hT (coreClosure_mono hu hm)
      simpa [upper,uniformEX,upperGraph] using hx
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply uniform_E_depth hp ht.1 ht.2 _ hT
      simpa [upper,uniformEX,upperGraph] using hx

/-- The fixed p=5 curve handles actual heights17,18,19. -/
theorem fixed_five_separator {h : ℤ} (hl : 17≤h) (hu : h≤19) :
    RightShapeArcs.HasRightArcsWith h 5 (CertifiedDepth h.toNat 6) := by
  apply ProperShapeGeometry.of_five_arcs (p:=5) (h:=h) (by norm_num)
    (by norm_num; exact hl) (by norm_num; exact hu)
    (a:=1931/1250) (b:=241/5000) (k:=609/1000) (g:=1349/500)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [join])
  · intro t ht c hx hT
    constructor
    · intro hm
      apply fixed_A_excluded ht.1 ht.2 _ _ (coreClosure_mono hu hm)
      · rw [hx]
        norm_num [lower,fixedAX,chartX]
        ring
      · convert hT using 1; norm_num
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply fixed_A_depth ht.1 ht.2 _ _
      · rw [hx]
        norm_num [lower,fixedAX,chartX]
        ring
      · convert hT using 1; norm_num

  · intro t ht c hx hT
    constructor
    · intro hm
      apply fixed_B_excluded ht.1 ht.2 _ _ (coreClosure_mono hu hm)
      · rw [hx]
        norm_num [lower,upper,join,fixedBX,chartX]
        ring
      · convert hT using 1; norm_num [join]
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply fixed_B_depth ht.1 ht.2 _ _
      · rw [hx]
        norm_num [lower,upper,join,fixedBX,chartX]
        ring
      · convert hT using 1; norm_num [join]

  · intro t ht c hx hT
    constructor
    · intro hm
      apply fixed_C_excluded ht.1 ht.2 _ _ (coreClosure_mono hu hm)
      · rw [hx]
        norm_num [upper,join,fixedCX]
      · rw [hT]
        norm_num [join]
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply fixed_C_depth ht.1 ht.2 _ _
      · rw [hx]
        norm_num [upper,join,fixedCX]
      · rw [hT]
        norm_num [join]

  · intro t ht c hx hT
    constructor
    · intro hm
      apply fixed_D_excluded ht.1 ht.2 _ _ (coreClosure_mono hu hm)
      · rw [hx]
        norm_num [upper,fixedDX]
        ring
      · rw [hT]
        norm_num
        ring
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply fixed_D_depth ht.1 ht.2 _ _
      · rw [hx]
        norm_num [upper,fixedDX]
        ring
      · rw [hT]
        norm_num
        ring

  · intro t ht c hx hT
    constructor
    · intro hm
      apply fixed_E_excluded ht.1 ht.2 _ _ (coreClosure_mono hu hm)
      · rw [hx]
        norm_num [upper,fixedEX]
      · rw [hT]
        norm_num
    · apply certified_mono_height (Int.toNat_le_toNat hu)
      apply fixed_E_depth ht.1 ht.2 _ _
      · rw [hx]
        norm_num [upper,fixedEX]
      · rw [hT]
        norm_num

/-- The proper field of the classification coverage, with every hypothesis discharged. -/
theorem proper_family (h q : ℤ) (hq : 5≤q) (hl : q^2+1≤h)
    (hu : h≤q*(q+1)-1) : RightShapeArcs.HasRightArcsWith h 5 (CertifiedDepth h.toNat 6) := by
  apply uniform_separator (p:=q+1) (by omega) <;> nlinarith

end ArithmeticTopology.ProperShapeSeparators
#print axioms ArithmeticTopology.ProperShapeSeparators.uniform_separator
#print axioms ArithmeticTopology.ProperShapeSeparators.fixed_five_separator
#print axioms ArithmeticTopology.ProperShapeSeparators.proper_family
