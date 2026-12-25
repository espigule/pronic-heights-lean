import ArithmeticTopology.GraphSeparatorGeometry

/-! A bent graph with a horizontal connector separates through its explicit open
side. No Jordan-curve or proper-line theorem is assumed. -/
noncomputable section
open Set
namespace ArithmeticTopology.BentGraphSeparatorGeometry

def region (A B : ℝ → ℝ) (T : ℝ) : Set ℂ :=
  {z | z.im^2 < T ∧ A (z.im^2) < z.re} ∪ {z | B (z.im^2) < z.re}

theorem region_isOpen {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    (T : ℝ) : IsOpen (region A B T) := by
  classical
  have hi : Continuous (fun z : ℂ => z.im^2) := Complex.continuous_im.pow 2
  exact ((isOpen_lt hi continuous_const).inter
    (isOpen_lt (hA.comp hi) Complex.continuous_re)).union
      (isOpen_lt (hB.comp hi) Complex.continuous_re)

/-- The actual frontier consists only of the lower graph, horizontal connector,
and upper graph. Squared imaginary coordinates cover both conjugate branches. -/
theorem frontier_three_parts {A B : ℝ → ℝ} (hA : Continuous A) (hB : Continuous B)
    {T : ℝ} (horder : ∀ t ∈ Icc (0:ℝ) T, A t ≤ B t)
    {z : ℂ} (hz : z ∈ frontier (region A B T)) :
    (z.im^2 ≤ T ∧ z.re=A (z.im^2)) ∨
    (z.im^2=T ∧ A T ≤ z.re ∧ z.re ≤ B T) ∨
    (T ≤ z.im^2 ∧ z.re=B (z.im^2)) := by
  classical
  have hi : Continuous (fun z : ℂ => z.im^2) := Complex.continuous_im.pow 2
  have hca : IsClosed {z : ℂ | z.im^2 ≤ T ∧ A (z.im^2) ≤ z.re} :=
    (isClosed_le hi continuous_const).inter (isClosed_le (hA.comp hi) Complex.continuous_re)
  have hcb : IsClosed {z : ℂ | B (z.im^2) ≤ z.re} :=
    isClosed_le (hB.comp hi) Complex.continuous_re
  have hcl : closure (region A B T) ⊆
      {z : ℂ | z.im^2 ≤ T ∧ A (z.im^2) ≤ z.re} ∪ {z : ℂ | B (z.im^2) ≤ z.re} := by
    apply closure_minimal _ (hca.union hcb)
    intro z hz
    change (z.im^2<T ∧ A (z.im^2)<z.re) ∨ B (z.im^2)<z.re at hz
    rcases hz with ha|hb
    · exact Or.inl ⟨ha.1.le,ha.2.le⟩
    · right
      exact le_of_lt hb
  have hout : z ∉ region A B T := by
    intro hu
    exact hz.2 (by rwa [(region_isOpen hA hB T).interior_eq])
  have hub : z.re ≤ B (z.im^2) := by
    exact le_of_not_gt (fun hh => hout (Or.inr hh))
  have hua : z.im^2<T → z.re ≤ A (z.im^2) := by
    intro ht
    exact le_of_not_gt (fun hh => hout (Or.inl ⟨ht,hh⟩))
  rcases lt_trichotomy (z.im^2) T with ht|ht|ht
  · left
    refine ⟨ht.le,?_⟩
    apply le_antisymm (hua ht)
    rcases hcl hz.1 with ha|hb
    · exact ha.2
    · exact (horder _ ⟨sq_nonneg _,ht.le⟩).trans hb
  · right; left
    refine ⟨ht,?_,?_⟩
    · rcases hcl hz.1 with ha|hb
      · simpa [ht] using ha.2
      · exact (horder T ⟨by nlinarith [sq_nonneg z.im],le_rfl⟩).trans (by simpa [ht] using hb)
    · simpa [ht] using hub
  · right; right
    refine ⟨ht.le,le_antisymm hub ?_⟩
    rcases hcl hz.1 with ha|hb
    · exact False.elim (not_le_of_gt ht ha.1)
    · exact hb

/-- Actual exclusions of the three boundary parts and actual core points on
both sides produce the genuine separator predicate. -/
theorem separator_of_three_parts {h : ℤ} {A B : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) {T : ℝ}
    (horder : ∀ t ∈ Icc (0:ℝ) T, A t ≤ B t)
    (hlower : ∀ z : ℂ, z.im^2 ≤ T → z.re=A (z.im^2) → z ∉ coreClosure h)
    (hconnector : ∀ z : ℂ, z.im^2=T → A T ≤ z.re → z.re ≤ B T → z ∉ coreClosure h)
    (hupper : ∀ z : ℂ, T ≤ z.im^2 → z.re=B (z.im^2) → z ∉ coreClosure h)
    {x y : ℂ} (hx : x ∈ coreClosure h) (hxU : x ∈ region A B T)
    (hy : y ∈ coreClosure h) (hyU : y ∉ region A B T) :
    Classification.HasCoreSeparator h := by
  refine ⟨region A B T,region_isOpen hA hB T,?_,x,y,hx,hxU,hy,hyU⟩
  apply Set.disjoint_left.mpr
  intro z hz
  rcases frontier_three_parts hA hB horder hz with ha|hb|hc
  · exact hlower z ha.1 ha.2
  · exact hconnector z hb.1 hb.2.1 hb.2.2
  · exact hupper z hc.1 hc.2

end ArithmeticTopology.BentGraphSeparatorGeometry
#print axioms ArithmeticTopology.BentGraphSeparatorGeometry.region_isOpen
#print axioms ArithmeticTopology.BentGraphSeparatorGeometry.frontier_three_parts
#print axioms ArithmeticTopology.BentGraphSeparatorGeometry.separator_of_three_parts
