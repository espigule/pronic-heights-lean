import ArithmeticTopology.FullAntennaDeformation

/-! Exact four-interval description of the real attachments, with no
assumptions on the nonreal geometry beyond the actual polynomial-root/core
definitions. -/
noncomputable section
open Set
namespace ArithmeticTopology.FourRealAttachments

def intervals (h : ℕ) (a : ℝ) : Set ℝ :=
  (Ico (-(h:ℝ)-1) (-a) ∪ Ioc (-a⁻¹) (-((h:ℝ)+1)⁻¹)) ∪
  (Ico (((h:ℝ)+1)⁻¹) a⁻¹ ∪ Ioc a ((h:ℝ)+1))

theorem intervals_nonempty {h:ℕ} {a:ℝ} (ha:1<a) (hA:a<(h:ℝ)+1) :
    (Ico (-(h:ℝ)-1) (-a)).Nonempty ∧
    (Ioc (-a⁻¹) (-((h:ℝ)+1)⁻¹)).Nonempty ∧
    (Ico (((h:ℝ)+1)⁻¹) a⁻¹).Nonempty ∧
    (Ioc a ((h:ℝ)+1)).Nonempty := by
  have hi:((h:ℝ)+1)⁻¹<a⁻¹ := (inv_lt_inv₀ (by positivity) (by linarith)).mpr hA
  exact ⟨nonempty_Ico.mpr (by linarith),nonempty_Ioc.mpr (by linarith),
    nonempty_Ico.mpr hi,nonempty_Ioc.mpr hA⟩

/-- All six pairs of the four displayed intervals are disjoint. -/
theorem pairwise_disjoint {h:ℕ} {a:ℝ} (ha:1<a) :
    Disjoint (Ico (-(h:ℝ)-1) (-a)) (Ioc (-a⁻¹) (-((h:ℝ)+1)⁻¹)) ∧
    Disjoint (Ico (-(h:ℝ)-1) (-a)) (Ico (((h:ℝ)+1)⁻¹) a⁻¹) ∧
    Disjoint (Ico (-(h:ℝ)-1) (-a)) (Ioc a ((h:ℝ)+1)) ∧
    Disjoint (Ioc (-a⁻¹) (-((h:ℝ)+1)⁻¹)) (Ico (((h:ℝ)+1)⁻¹) a⁻¹) ∧
    Disjoint (Ioc (-a⁻¹) (-((h:ℝ)+1)⁻¹)) (Ioc a ((h:ℝ)+1)) ∧
    Disjoint (Ico (((h:ℝ)+1)⁻¹) a⁻¹) (Ioc a ((h:ℝ)+1)) := by
  have hai:a⁻¹<1 := inv_lt_one_of_one_lt₀ ha
  have hAi:0<((h:ℝ)+1)⁻¹ := inv_pos.mpr (by positivity)
  repeat' apply And.intro
  all_goals
    apply Set.disjoint_left.mpr
    rintro x ⟨h1,h2⟩ ⟨h3,h4⟩
    linarith

theorem intervals_iff {h : ℕ} {a x : ℝ} (ha : 1<a) :
    x∈intervals h a ↔ x≠0 ∧ ((h:ℝ)+1)⁻¹≤|x| ∧ |x|≤(h:ℝ)+1 ∧
      ¬(a⁻¹≤|x| ∧ |x|≤a) := by
  have hA : 0 < ((h:ℝ)+1)⁻¹ := inv_pos.mpr (by positivity)
  have ha0 : 0 < a := by linarith
  have hai : 0 < a⁻¹ := inv_pos.mpr ha0
  have hai1 : a⁻¹<1 := inv_lt_one_of_one_lt₀ ha
  have hhn : (0:ℝ)≤h := Nat.cast_nonneg h
  have hAi1 : ((h:ℝ)+1)⁻¹≤1 := (inv_le_one₀ (by positivity)).mpr
    (by linarith)
  simp only [intervals,mem_union,mem_Ico,mem_Ioc,not_and_or,not_le]
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
    constructor
    · rintro ((⟨h1,h2⟩|⟨h1,h2⟩)|(⟨h1,h2⟩|⟨h1,h2⟩))
      · linarith
      · linarith
      · exact ⟨by linarith,h1,by linarith,Or.inl h2⟩
      · exact ⟨by linarith,by linarith,h2,Or.inr h1⟩
    · rintro ⟨_,hl,hu,he|he⟩
      · exact Or.inr (Or.inl ⟨hl,he⟩)
      · exact Or.inr (Or.inr ⟨he,hu⟩)
  · have hxn : x<0 := lt_of_not_ge hx
    rw [abs_of_neg hxn]
    constructor
    · rintro ((⟨h1,h2⟩|⟨h1,h2⟩)|(⟨h1,h2⟩|⟨h1,h2⟩))
      · refine ⟨ne_of_lt hxn,?_,?_,Or.inr ?_⟩ <;> linarith
      · refine ⟨ne_of_lt hxn,?_,?_,Or.inl ?_⟩ <;> linarith
      · linarith
      · linarith
    · rintro ⟨_,hl,hu,he|he⟩
      · exact Or.inl (Or.inr ⟨by linarith,by linarith⟩)
      · exact Or.inl (Or.inl ⟨by linarith,by linarith⟩)

theorem complement_eq {h : ℕ} (hh : 1≤h) {a : ℝ} (ha : 1<a)
    (htrace : ∀ x:ℝ,(x:ℂ)∈coreClosure (h:ℤ) ↔ a⁻¹≤|x| ∧ |x|≤a) :
    rootClosure (h:ℤ) \ (coreClosure (h:ℤ) ∪ {0}) =
      Complex.ofReal '' intervals h a := by
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    have hzc : z∉coreClosure (h:ℤ) := fun hc=>hn (Or.inl hc)
    have hzi : z.im=0 := by
      by_contra hi
      exact hzc (GeometricInputs.nonreal_rootClosure_mem_core hz hi)
    have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [hzi]
    have hr := (RealSlice.real_rootClosure_iff hh z.re).mp (he ▸ hz)
    have hz0 : z.re≠0 := by
      intro H
      apply hn
      exact Or.inr (mem_singleton_iff.mpr (he.trans (by rw [H]; simp)))
    refine ⟨z.re,(intervals_iff ha).mpr ⟨hz0,?_,?_,?_⟩,he.symm⟩
    · exact (hr.resolve_left hz0).1
    · exact (hr.resolve_left hz0).2
    · intro hc
      exact hzc (he.symm ▸ (htrace z.re).mpr hc)
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨hx0,hl,hu,hc⟩ := (intervals_iff ha).mp hx
    refine ⟨(RealSlice.real_rootClosure_iff hh x).mpr (Or.inr ⟨hl,hu⟩),?_⟩
    rintro (hz|hz)
    · exact hc ((htrace x).mp hz)
    · exact hx0 (Complex.ofReal_eq_zero.mp (mem_singleton_iff.mp hz))

end ArithmeticTopology.FourRealAttachments
#print axioms ArithmeticTopology.FourRealAttachments.intervals_nonempty
#print axioms ArithmeticTopology.FourRealAttachments.pairwise_disjoint
#print axioms ArithmeticTopology.FourRealAttachments.intervals_iff
#print axioms ArithmeticTopology.FourRealAttachments.complement_eq
