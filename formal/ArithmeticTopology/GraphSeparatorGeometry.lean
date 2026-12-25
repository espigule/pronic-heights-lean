import ArithmeticTopology.ParabolicSeparatorGeometry

/-! Continuous left/right graph geometry for bounded core separators in
(Re c,(Im c)^2), including affine and piecewise-affine sides. -/
noncomputable section
open Set
namespace ArithmeticTopology.GraphSeparatorGeometry

def region (L R : ℝ → ℝ) (H : ℝ) : Set ℂ :=
  {z | z.im^2 < H ∧ L (z.im^2) < z.re ∧ z.re < R (z.im^2)}

theorem region_isOpen {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R)
    (H : ℝ) : IsOpen (region L R H) := by
  have hi : Continuous (fun z : ℂ => z.im^2) := Complex.continuous_im.pow 2
  exact (isOpen_lt hi continuous_const).inter
    ((isOpen_lt (hL.comp hi) Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re (hR.comp hi)))

/-- The true frontier is covered by the left graph, top edge and right graph.
No extra real-axis edge, simple-curve premise, or convexity premise is needed. -/
theorem frontier_three_graphs {L R : ℝ → ℝ} (hL : Continuous L) (hR : Continuous R)
    {H : ℝ} (hH : 0 < H) (hwidth : L H < R H)
    {z : ℂ} (hz : z ∈ frontier (region L R H)) :
    ∃ t ∈ Icc (0:ℝ) 1,
      (z.re=L (t*H) ∧ z.im^2=t*H) ∨
      (z.re=(1-t)*L H+t*R H ∧ z.im^2=H) ∨
      (z.re=R (t*H) ∧ z.im^2=t*H) := by
  have hi : Continuous (fun z : ℂ => z.im^2) := Complex.continuous_im.pow 2
  have hclosed : IsClosed {z : ℂ | z.im^2 ≤ H ∧ L (z.im^2) ≤ z.re ∧ z.re ≤ R (z.im^2)} :=
    (isClosed_le hi continuous_const).inter
      ((isClosed_le (hL.comp hi) Complex.continuous_re).inter
        (isClosed_le Complex.continuous_re (hR.comp hi)))
  have hsub : closure (region L R H) ⊆
      {z : ℂ | z.im^2 ≤ H ∧ L (z.im^2) ≤ z.re ∧ z.re ≤ R (z.im^2)} :=
    closure_minimal (fun _ hz => ⟨hz.1.le,hz.2.1.le,hz.2.2.le⟩) hclosed
  obtain ⟨hT,hLeft,hRight⟩ := hsub hz.1
  by_cases heT : z.im^2=H
  · let t := (z.re-L H)/(R H-L H)
    have hd : 0 < R H-L H := sub_pos.mpr hwidth
    rw [heT] at hLeft hRight
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
    have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
    refine ⟨t,⟨ht0,ht1⟩,Or.inr (Or.inl ⟨?_,heT⟩)⟩
    dsimp [t]
    field_simp
    ring
  · have ht : z.im^2 < H := lt_of_le_of_ne hT heT
    have hcases : z.re=L (z.im^2) ∨ z.re=R (z.im^2) := by
      by_contra hn
      push_neg at hn
      have hu : z ∈ region L R H :=
        ⟨ht,lt_of_le_of_ne hLeft (Ne.symm hn.1),lt_of_le_of_ne hRight hn.2⟩
      exact hz.2 (by rwa [(region_isOpen hL hR H).interior_eq])
    let t := z.im^2/H
    have ht0 : 0 ≤ t := div_nonneg (sq_nonneg _) hH.le
    have ht1 : t ≤ 1 := (div_le_one hH).mpr hT
    have he : z.im^2=t*H := by dsimp [t]; field_simp
    refine ⟨t,⟨ht0,ht1⟩,?_⟩
    rcases hcases with hleft|hright
    · exact Or.inl ⟨by rw [← he,hleft],he⟩
    · exact Or.inr (Or.inr ⟨by rw [← he,hright],he⟩)

/-- Exact actual-core exclusions on the three graph families and actual
witnesses on the two sides yield the genuine core-separator predicate. -/
theorem separator_of_graphs {h : ℤ} {L R : ℝ → ℝ}
    (hL : Continuous L) (hR : Continuous R) {H : ℝ}
    (hH : 0 < H) (hwidth : L H < R H)
    (hleft : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=L (t*H) → z.im^2=t*H → z ∉ coreClosure h)
    (htop : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=(1-t)*L H+t*R H → z.im^2=H → z ∉ coreClosure h)
    (hright : ∀ t ∈ Icc (0:ℝ) 1, ∀ z : ℂ,
      z.re=R (t*H) → z.im^2=t*H → z ∉ coreClosure h)
    {x y : ℂ} (hx : x ∈ coreClosure h) (hxU : x ∈ region L R H)
    (hy : y ∈ coreClosure h) (hyU : y ∉ region L R H) :
    Classification.HasCoreSeparator h := by
  refine ⟨region L R H,region_isOpen hL hR H,?_,x,y,hx,hxU,hy,hyU⟩
  apply Set.disjoint_left.mpr
  intro z hz
  obtain ⟨t,ht,hcases⟩ := frontier_three_graphs hL hR hH hwidth hz
  rcases hcases with hl|htp|hr
  · exact hleft t ht z hl.1 hl.2
  · exact htop t ht z htp.1 htp.2
  · exact hright t ht z hr.1 hr.2

end ArithmeticTopology.GraphSeparatorGeometry
#print axioms ArithmeticTopology.GraphSeparatorGeometry.region_isOpen
#print axioms ArithmeticTopology.GraphSeparatorGeometry.frontier_three_graphs
#print axioms ArithmeticTopology.GraphSeparatorGeometry.separator_of_graphs
