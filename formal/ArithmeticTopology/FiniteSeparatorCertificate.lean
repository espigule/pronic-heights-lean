import ArithmeticTopology.RationalBallEscape
import ArithmeticTopology.Classification

/-! Finite rational disk-cover certificates for actual core separation.
Analytic exclusion is supplied by the proved checker; the remaining inputs
are the explicit boundary cover and nonreal polynomial-root witnesses. -/

namespace ArithmeticTopology.FiniteSeparatorCertificate
open RationalEscapeChecker

structure DiskData where
  center : QPoint
  bound : ℚ
  radius : ℚ
  lowerRadius : ℚ
  depth : ℕ

/-- Every acceptance condition is exact rational or finite integer arithmetic. -/
def accepted (h : ℕ) (D : DiskData) : Bool :=
  decide (0 ≤ D.bound) && decide (0 ≤ D.radius) && decide (1 < D.lowerRadius) &&
  decide ((D.lowerRadius+D.radius)^2 < sqNorm D.center) &&
  decide ((h : ℚ) ≤ D.bound*(D.lowerRadius-1)) &&
  RationalBallEscape.check h D.center D.bound D.radius D.depth (1,0) 0

def carrier (D : DiskData) : Set ℂ := Metric.closedBall (embed D.center) (D.radius : ℝ)

theorem accepted_iff (h : ℕ) (D : DiskData) : accepted h D = true ↔
    0 ≤ D.bound ∧ 0 ≤ D.radius ∧ 1 < D.lowerRadius ∧
    (D.lowerRadius+D.radius)^2 < sqNorm D.center ∧
    (h : ℚ) ≤ D.bound*(D.lowerRadius-1) ∧
    RationalBallEscape.check h D.center D.bound D.radius D.depth (1,0) 0 = true := by
  simp [accepted, Bool.and_eq_true, and_assoc]

/-- A checked data row excludes its whole disk from the actual root closure. -/
theorem accepted_disjoint_rootClosure {h : ℕ} (hh : 1 ≤ h) {D : DiskData}
    (hd : accepted h D = true) : Disjoint (carrier D) (rootClosure (h : ℤ)) := by
  obtain ⟨hB,hδ,hρ,hcenter,hbudget,ht⟩ := (accepted_iff h D).mp hd
  exact RationalBallEscape.checked_disk_disjoint_rootClosure hh hB hδ hρ hcenter hbudget ht

/-- No point of an accepted disk union belongs to the actual core. -/
theorem accepted_union_disjoint_core {ι : Type*} {h : ℕ} (hh : 1 ≤ h)
    (D : ι → DiskData) (hd : ∀ i, accepted h (D i) = true) :
    Disjoint (⋃ i, carrier (D i)) (coreClosure (h : ℤ)) := by
  apply Set.disjoint_left.mpr
  intro c hc hr
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hc
  exact Set.disjoint_left.mp (accepted_disjoint_rootClosure hh (hd i)) hi
    (GeometricInputs.core_subset_rootClosure _ hr)

/-- Actual core separation follows from a finite checked boundary cover and
actual nonreal bounded-height polynomial roots on opposite sides.
No geometric exclusion or disconnectedness statement is a hypothesis. -/
theorem separator_of_finite_checked_cover {ι : Type*} [Fintype ι]
    {h : ℕ} (hh : 1 ≤ h) (D : ι → DiskData) (hd : ∀ i, accepted h (D i) = true)
    {U : Set ℂ} (hU : IsOpen U) (hcover : frontier U ⊆ ⋃ i, carrier (D i))
    {x y : ℂ} (hx : x ∈ nonrealRootSet (h : ℤ)) (hy : y ∈ nonrealRootSet (h : ℤ))
    (hxu : x ∈ U) (hyu : y ∉ U) : Classification.HasCoreSeparator (h : ℤ) := by
  exact ⟨U,hU,(accepted_union_disjoint_core hh D hd).mono_left hcover,
    x,y,subset_closure hx,hxu,subset_closure hy,hyu⟩

/-- The same certificate proves disconnection of the actual global core. -/
theorem not_connected_of_finite_checked_cover {ι : Type*} [Fintype ι]
    {h : ℕ} (hh : 1 ≤ h) (D : ι → DiskData) (hd : ∀ i, accepted h (D i) = true)
    {U : Set ℂ} (hU : IsOpen U) (hcover : frontier U ⊆ ⋃ i, carrier (D i))
    {x y : ℂ} (hx : x ∈ nonrealRootSet (h : ℤ)) (hy : y ∈ nonrealRootSet (h : ℤ))
    (hxu : x ∈ U) (hyu : y ∉ U) : ¬ IsConnected (coreClosure (h : ℤ)) :=
  Classification.core_separator_not_connected
    (separator_of_finite_checked_cover hh D hd hU hcover hx hy hxu hyu)

def heightOneDisk : DiskData := ⟨(3/2,1),2,1/1000,3/2,2⟩

theorem heightOneDisk_accepted : accepted 1 heightOneDisk = true := by
  norm_num [accepted, heightOneDisk, sqNorm, RationalBallEscape.height_one_disk_check]

end ArithmeticTopology.FiniteSeparatorCertificate

#print axioms ArithmeticTopology.FiniteSeparatorCertificate.accepted_disjoint_rootClosure
#print axioms ArithmeticTopology.FiniteSeparatorCertificate.separator_of_finite_checked_cover
#print axioms ArithmeticTopology.FiniteSeparatorCertificate.not_connected_of_finite_checked_cover
#print axioms ArithmeticTopology.FiniteSeparatorCertificate.heightOneDisk_accepted
