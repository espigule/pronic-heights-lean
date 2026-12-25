import ArithmeticTopology.AntennaDeformation
import ArithmeticTopology.RootSymmetry

/-! Literal two-antenna geometry in the open exterior, with only the positive
real trace as a hypothesis. Unit-circle membership and sign symmetry recover
the complete signed trace needed by the actual deformation. -/
noncomputable section
open Set
namespace ArithmeticTopology.ExteriorAntennaGeometry
open AntennaDeformation

theorem signed_trace {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    ∀x:ℝ,1≤|x| → ((x:ℂ)∈coreClosure (h:ℤ) ↔ |x|≤a) := by
  intro x hx
  by_cases he:|x|=1
  · have hc:(x:ℂ)∈coreClosure (h:ℤ):=
      GeometricInputs.unit_circle_subset_coreClosure (by exact_mod_cast hh) (by simpa using he)
    simp only [he]
    exact iff_of_true hc ha.le
  have hx1:1< |x|:=lt_of_le_of_ne hx (Ne.symm he)
  have hs:((|x|:ℝ):ℂ)∈coreClosure (h:ℤ) ↔ (x:ℂ)∈coreClosure (h:ℤ) := by
    by_cases hn:0≤x
    · simp [abs_of_nonneg hn]
    · simpa only [abs_of_neg (lt_of_not_ge hn),Complex.ofReal_neg] using
        RootSymmetry.core_neg_iff (h:ℤ) (x:ℂ)
  exact hs.symm.trans (hp |x| hx1)

theorem real_trace {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    {x:ℝ | (x:ℂ)∈exteriorCore (h:ℤ)} = Ico (-a) (-1) ∪ Ioc 1 a := by
  ext x
  change (((x:ℂ)∈coreClosure (h:ℤ) ∧ 1<‖(x:ℂ)‖) ↔ _)
  simp only [Complex.norm_real,Real.norm_eq_abs,mem_union,mem_Ico,mem_Ioc]
  constructor
  · rintro ⟨hc,hx⟩
    have hb:|x|≤a:=(signed_trace hh ha hp x hx.le).mp hc
    rcases abs_le.mp hb with ⟨hlo,hhi⟩
    rcases lt_abs.mp hx with hpos|hneg
    · exact Or.inr ⟨hpos,hhi⟩
    · exact Or.inl ⟨hlo,by linarith⟩
  · rintro (⟨hlo,hhi⟩|⟨hlo,hhi⟩)
    · have hx:1< |x|:=lt_abs.mpr (Or.inr (by linarith))
      exact ⟨(signed_trace hh ha hp x hx.le).mpr (by rw [abs_of_neg (by linarith)];linarith),hx⟩
    · have hx:1< |x|:=lt_abs.mpr (Or.inl hlo)
      exact ⟨(signed_trace hh ha hp x hx.le).mpr (by rw [abs_of_pos (by linarith)];exact hhi),hx⟩

theorem real_difference_iff {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) (x:ℝ) :
    (x:ℂ)∈exteriorRoots (h:ℤ)\exteriorCore (h:ℤ) ↔ |x|≤(h:ℝ)+1 ∧ a< |x| := by
  constructor
  · rintro ⟨⟨hr,hx⟩,hc⟩
    have hx':1< |x|:=by simpa using hx
    refine ⟨(RealSlice.exterior_real_root_iff hh hx').mp hr,?_⟩
    apply lt_of_not_ge
    intro hxa
    exact hc ⟨(signed_trace hh ha hp x hx'.le).mpr hxa,hx⟩
  · rintro ⟨hr,hxa⟩
    have hx:1< |x|:=ha.trans hxa
    refine ⟨⟨(RealSlice.exterior_real_root_iff hh hx).mpr hr,by simpa using hx⟩,?_⟩
    intro hc
    exact (not_le_of_gt hxa) ((signed_trace hh ha hp x hx.le).mp hc.1)

theorem two_attachments {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    exteriorRoots (h:ℤ)\exteriorCore (h:ℤ) =
      Complex.ofReal '' (Ico (-(h:ℝ)-1) (-a) ∪ Ioc a ((h:ℝ)+1)) := by
  ext z
  constructor
  · intro hz
    have hi:z.im=0 := by
      by_contra hn
      exact hz.2 ⟨GeometricInputs.nonreal_rootClosure_mem_core hz.1.1 hn,hz.1.2⟩
    have he:z=(z.re:ℂ):=by apply Complex.ext <;> simp [hi]
    have hx:|z.re|≤(h:ℝ)+1 ∧ a< |z.re| :=
      (real_difference_iff hh ha hp z.re).mp (he ▸ hz)
    refine ⟨z.re,?_,he.symm⟩
    rcases abs_le.mp hx.1 with ⟨hl,hu⟩
    rcases lt_abs.mp hx.2 with hr|hr
    · exact Or.inr ⟨hr,hu⟩
    · exact Or.inl ⟨by linarith,by linarith⟩
  · rintro ⟨x,hx,rfl⟩
    apply (real_difference_iff hh ha hp x).mpr
    rcases hx with ⟨hl,hu⟩|⟨hl,hu⟩
    · rw [abs_of_neg (by linarith : x<0)]
      constructor <;> linarith
    · rw [abs_of_pos (by linarith : 0<x)]
      exact ⟨hu,hl⟩

def IsStrongDeformationRetract (target ambient:Set ℂ) : Prop :=
  target⊆ambient ∧ ∃H:ℝ × ℂ→ℂ,
    ContinuousOn H (Icc (0:ℝ) 1 ×ˢ ambient) ∧
    (∀z∈ambient,H (0,z)=z) ∧ (∀z∈ambient,H (1,z)∈target) ∧
    (∀t∈Icc (0:ℝ) 1,∀z∈ambient,H (t,z)∈ambient) ∧
    (∀t∈Icc (0:ℝ) 1,∀z∈target,H (t,z)=z)

theorem strong_deformation {h:ℕ} (hh:1≤h) {a:ℝ} (ha:1<a)
    (hp:∀x:ℝ,1<x → ((x:ℂ)∈coreClosure (h:ℤ) ↔ x≤a)) :
    IsStrongDeformationRetract (exteriorCore (h:ℤ)) (exteriorRoots (h:ℤ)) :=
  AntennaDeformation.strong_deformation_exterior hh ha (signed_trace hh ha hp)

end ArithmeticTopology.ExteriorAntennaGeometry
#print axioms ArithmeticTopology.ExteriorAntennaGeometry.signed_trace
#print axioms ArithmeticTopology.ExteriorAntennaGeometry.real_trace
#print axioms ArithmeticTopology.ExteriorAntennaGeometry.real_difference_iff
#print axioms ArithmeticTopology.ExteriorAntennaGeometry.two_attachments
#print axioms ArithmeticTopology.ExteriorAntennaGeometry.strong_deformation
