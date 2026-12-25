import ArithmeticTopology.FourRealAttachments
import ArithmeticTopology.HeightTwoClassification
import ArithmeticTopology.HeightSixClassification
import ArithmeticTopology.PronicClassification

/-! Literal whole-plane attachment and deformation theorems at every connected
height, with the Tribonacci endpoint only at height two. -/
noncomputable section
open Set
namespace ArithmeticTopology.ConnectedHeightAttachments

def height (q:ℕ) : ℕ := q*(q-1)
def endpoint (q:ℕ) : ℝ := if q=2 then TribonacciParameter.rho else q

theorem height_pos {q:ℕ} (hq:2≤q) : 1≤height q := by
  unfold height
  have : 1≤q-1 := by omega
  nlinarith

theorem endpoint_gt_one {q:ℕ} (hq:2≤q) : 1<endpoint q := by
  unfold endpoint
  split_ifs with he
  · exact TribonacciParameter.rho_bounds.2.2.1
  · exact_mod_cast (show 1<q by omega)

theorem endpoint_lt_height_add_one {q:ℕ} (hq:2≤q) :
    endpoint q<(height q:ℝ)+1 := by
  by_cases h2:q=2
  · subst q
    simp only [endpoint,if_pos rfl,height]
    norm_num
    exact TribonacciParameter.rho_bounds.2.2.2.trans (by norm_num)
  · have h3:(3:ℝ)≤q := by exact_mod_cast (show 3≤q by omega)
    simp only [endpoint,if_neg h2,height,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
    nlinarith

theorem real_core_iff {q:ℕ} (hq:2≤q) {x:ℝ} :
    (x:ℂ)∈coreClosure (height q:ℤ) ↔ (endpoint q)⁻¹≤|x| ∧ |x|≤endpoint q := by
  by_cases h2:q=2
  · subst q
    simpa [height,endpoint] using (HeightTwoClassification.real_core_iff (x:=x))
  by_cases h3:q=3
  · subst q
    simpa [height,endpoint,one_div] using (HeightSixClassification.real_core_iff (x:=x))
  · have h4:4≤q := by omega
    simpa only [height,endpoint,if_neg h2,Nat.cast_mul,
      Nat.cast_sub (by omega : 1≤q),Nat.cast_one] using
      (PronicClassification.real_core_iff h4 (x:=x))

theorem exterior_real_core_iff {q:ℕ} (hq:2≤q) {x:ℝ} (hx:1≤|x|) :
    (x:ℂ)∈coreClosure (height q:ℤ) ↔ |x|≤endpoint q := by
  rw [real_core_iff hq]
  exact and_iff_right ((inv_lt_one_of_one_lt₀ (endpoint_gt_one hq)).le.trans hx)

theorem real_core_trace {q:ℕ} (hq:2≤q) :
    {x:ℝ | (x:ℂ)∈coreClosure (height q:ℤ)} =
      Icc (-endpoint q) (-(endpoint q)⁻¹) ∪ Icc ((endpoint q)⁻¹) (endpoint q) := by
  ext x
  simp only [mem_setOf_eq,real_core_iff hq,mem_union,mem_Icc]
  rw [abs_le]
  constructor
  · rintro ⟨hl,hlo,hhi⟩
    rcases le_abs.mp hl with hn|hp
    · exact Or.inr ⟨hn,hhi⟩
    · exact Or.inl ⟨hlo,by linarith⟩
  · rintro (⟨hlo,hhi⟩|⟨hlo,hhi⟩)
    · exact ⟨le_abs.mpr (Or.inr (by linarith)),hlo,by
        have := endpoint_gt_one hq
        have := inv_pos.mpr (lt_trans zero_lt_one this)
        linarith⟩
    · exact ⟨le_abs.mpr (Or.inl hlo),by
        have := endpoint_gt_one hq
        have := inv_pos.mpr (lt_trans zero_lt_one this)
        linarith,hhi⟩

theorem four_attachments {q:ℕ} (hq:2≤q) :
    rootClosure (height q:ℤ) \ (coreClosure (height q:ℤ) ∪ {0}) =
      Complex.ofReal '' FourRealAttachments.intervals (height q) (endpoint q) :=
  FourRealAttachments.complement_eq (height_pos hq) (endpoint_gt_one hq)
    (fun _=>real_core_iff hq)

theorem four_attachments_nonempty {q:ℕ} (hq:2≤q) :
    (Ico (-(height q:ℝ)-1) (-endpoint q)).Nonempty ∧
    (Ioc (-(endpoint q)⁻¹) (-((height q:ℝ)+1)⁻¹)).Nonempty ∧
    (Ico (((height q:ℝ)+1)⁻¹) (endpoint q)⁻¹).Nonempty ∧
    (Ioc (endpoint q) ((height q:ℝ)+1)).Nonempty :=
  FourRealAttachments.intervals_nonempty (endpoint_gt_one hq) (endpoint_lt_height_add_one hq)

theorem core_locallyConnected {q:ℕ} (hq:2≤q) :
    LocallyConnectedSpace (coreClosure (height q:ℤ)) :=
  WholePlaneLocalConnectedness.core_locallyConnected_of_real_trace
    (height_pos hq) (endpoint_gt_one hq).le (fun _ hx=>exterior_real_core_iff hq hx)

/-- Explicit strong-deformation predicate; the homotopy is joint-continuous,
starts at the identity, ends in the target, stays in the ambient set, and fixes
the target throughout. -/
def IsStrongDeformationRetract (target ambient:Set ℂ) : Prop :=
  target⊆ambient ∧ ∃H:ℝ × ℂ→ℂ,
    ContinuousOn H (Icc (0:ℝ) 1 ×ˢ ambient) ∧
    (∀z∈ambient,H (0,z)=z) ∧
    (∀z∈ambient,H (1,z)∈target) ∧
    (∀t∈Icc (0:ℝ) 1,∀z∈ambient,H (t,z)∈ambient) ∧
    (∀t∈Icc (0:ℝ) 1,∀z∈target,H (t,z)=z)

theorem nonzero_strong_deformation {q:ℕ} (hq:2≤q) :
    IsStrongDeformationRetract (coreClosure (height q:ℤ))
      (rootClosure (height q:ℤ) \ {0}) := by
  simpa only [IsStrongDeformationRetract,WholeAntennaDeformation.nonzeroRoots,
    diff_eq,mem_compl_iff,mem_singleton_iff] using
    WholeAntennaDeformation.strong_deformation (height_pos hq) (endpoint_gt_one hq)
      (fun _ hx=>exterior_real_core_iff hq hx)

theorem full_strong_deformation {q:ℕ} (hq:2≤q) :
    IsStrongDeformationRetract (coreClosure (height q:ℤ) ∪ {0})
      (rootClosure (height q:ℤ)) :=
  FullAntennaDeformation.strong_deformation (height_pos hq) (endpoint_gt_one hq)
    (fun _ hx=>exterior_real_core_iff hq hx)

end ArithmeticTopology.ConnectedHeightAttachments
#print axioms ArithmeticTopology.ConnectedHeightAttachments.height_pos
#print axioms ArithmeticTopology.ConnectedHeightAttachments.endpoint_gt_one
#print axioms ArithmeticTopology.ConnectedHeightAttachments.endpoint_lt_height_add_one
#print axioms ArithmeticTopology.ConnectedHeightAttachments.real_core_iff
#print axioms ArithmeticTopology.ConnectedHeightAttachments.exterior_real_core_iff
#print axioms ArithmeticTopology.ConnectedHeightAttachments.real_core_trace
#print axioms ArithmeticTopology.ConnectedHeightAttachments.four_attachments
#print axioms ArithmeticTopology.ConnectedHeightAttachments.four_attachments_nonempty
#print axioms ArithmeticTopology.ConnectedHeightAttachments.core_locallyConnected
#print axioms ArithmeticTopology.ConnectedHeightAttachments.nonzero_strong_deformation
#print axioms ArithmeticTopology.ConnectedHeightAttachments.full_strong_deformation
