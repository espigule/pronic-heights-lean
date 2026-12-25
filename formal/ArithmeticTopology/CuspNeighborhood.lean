import ArithmeticTopology.CuspSmallScale

noncomputable section
namespace ArithmeticTopology.CuspNeighborhood

/-- The complete proposed cusp, including its two edges, approaches the
real endpoint uniformly. -/
theorem near (r ε:ℝ) (hε:0<ε) : ∃δ0:ℝ, 0<δ0 ∧ δ0<1 ∧ ∀δ κ y:ℝ,
    0<δ→δ<δ0→0≤κ→κ≤1→
    |y|≤κ*Real.sqrt (δ/(1+Real.log (1/δ)))→
    ‖(⟨r-δ,y⟩:ℂ)-(r:ℂ)‖<ε := by
  let δ0 := min (1/2) (min (ε/4) ((ε/4)^2))
  have hδ0 : 0<δ0 := by dsimp [δ0]; positivity
  refine ⟨δ0,hδ0,lt_of_le_of_lt (min_le_left _ _) (by norm_num),?_⟩
  intro δ κ y hd hd0 hk hk1 hy
  have hdhalf : δ<1/2 := lt_of_lt_of_le hd0 (min_le_left _ _)
  have hdmin : δ<min (ε/4) ((ε/4)^2) := lt_of_lt_of_le hd0 (min_le_right _ _)
  have hdε : δ<ε/4 := lt_of_lt_of_le hdmin (min_le_left _ _)
  have hdsq : δ<(ε/4)^2 := lt_of_lt_of_le hdmin (min_le_right _ _)
  have hlog : 0≤Real.log (1/δ) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hden : 0<1+Real.log (1/δ) := by linarith
  have hfrac : δ/(1+Real.log (1/δ))≤δ := (div_le_iff₀ hden).mpr (by nlinarith)
  have hyroot : |y|≤Real.sqrt δ := by
    calc
      _ ≤κ*Real.sqrt (δ/(1+Real.log (1/δ))) := hy
      _ ≤1*Real.sqrt δ := mul_le_mul hk1 (Real.sqrt_le_sqrt hfrac) (Real.sqrt_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hsqrt : Real.sqrt δ<ε/4 := (Real.sqrt_lt' (by positivity)).mpr hdsq
  have hnorm := Complex.norm_le_abs_re_add_abs_im ((⟨r-δ,y⟩:ℂ)-(r:ℂ))
  have he : ((⟨r-δ,y⟩:ℂ)-(r:ℂ)).re= -δ := by simp
  rw [he] at hnorm
  simp only [abs_neg,abs_of_pos hd,Complex.sub_im,Complex.ofReal_im,sub_zero] at hnorm
  linarith only [hnorm,hyroot,hsqrt,hdε,hε]

end ArithmeticTopology.CuspNeighborhood
#print axioms ArithmeticTopology.CuspNeighborhood.near
