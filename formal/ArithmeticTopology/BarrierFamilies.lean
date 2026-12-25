import ArithmeticTopology.AlgebraicArcs
import ArithmeticTopology.NormPrefixExclusion
import ArithmeticTopology.FiniteSymbolicDepth

noncomputable section
namespace ArithmeticTopology.BarrierFamilies
open Set AlgebraicArcs CorePrefixExclusion

/-- Exactly the four coordinate changes used to copy exterior certificates. -/
def Coordinate (c z : ℂ) : Prop := c=z ∨ c=-z ∨ c=z⁻¹ ∨ c=-(z⁻¹)

def CertifiedDepth (h bound : ℕ) (z : ℂ) : Prop :=
  FiniteSymbolicDepth.HasSymbolicDepth h bound z ∨
    (∃c : ℂ,Coordinate c z ∧ ∃N≤bound,1<c.re ∧ NormPrefixExclusion.Escapes h c N (2*c.re,1)) ∨
    ∃c : ℂ,Coordinate c z ∧ 1+Real.sqrt (h:ℝ)<‖c‖

theorem coordinate_neg {c z : ℂ} (hc:Coordinate c z) : Coordinate c (-z) := by
  rcases hc with hc|hc|hc|hc
  · exact Or.inr (Or.inl (by simpa using hc))
  · exact Or.inl hc
  · exact Or.inr (Or.inr (Or.inr (by simpa using hc)))
  · exact Or.inr (Or.inr (Or.inl (by simpa using hc)))

theorem coordinate_inv {c z : ℂ} (hc:Coordinate c z) : Coordinate c z⁻¹ := by
  rcases hc with hc|hc|hc|hc
  · exact Or.inr (Or.inr (Or.inl (by simpa using hc)))
  · exact Or.inr (Or.inr (Or.inr (by simpa using hc)))
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)

theorem certified_neg {h bound : ℕ} {z:ℂ} (hz:CertifiedDepth h bound z) : CertifiedDepth h bound (-z) := by
  rcases hz with ⟨c,hc,hN⟩|⟨c,hc,hN⟩|⟨c,hc,hr⟩
  · exact Or.inl ⟨c,coordinate_neg hc,hN⟩
  · exact Or.inr (Or.inl ⟨c,coordinate_neg hc,hN⟩)
  · exact Or.inr (Or.inr ⟨c,coordinate_neg hc,hr⟩)

theorem certified_inv {h bound : ℕ} {z:ℂ} (hz:CertifiedDepth h bound z) : CertifiedDepth h bound z⁻¹ := by
  rcases hz with hs|⟨c,hc,hN⟩|⟨c,hc,hr⟩
  · exact Or.inl (FiniteSymbolicDepth.inverse_depth hs)
  · exact Or.inr (Or.inl ⟨c,coordinate_inv hc,hN⟩)
  · exact Or.inr (Or.inr ⟨c,coordinate_inv hc,hr⟩)

theorem certified_of_escape {h bound N:ℕ} {z:ℂ} (hN:N≤bound)
    (hr:1<z.re) (he:Escapes h z N (2*z.re,1)) : CertifiedDepth h bound z :=
  Or.inl ⟨z,Or.inl rfl,N,hN,hr,he⟩

theorem certified_of_norm_escape {h bound N:ℕ} {z:ℂ} (hN:N≤bound)
    (hr:1<z.re) (he:NormPrefixExclusion.Escapes h z N (2*z.re,1)) : CertifiedDepth h bound z :=
  Or.inr (Or.inl ⟨z,Or.inl rfl,N,hN,hr,he⟩)

theorem certified_of_radial {h bound:ℕ} {z:ℂ} (hr:1+Real.sqrt (h:ℝ)<‖z‖) :
    CertifiedDepth h bound z := Or.inr (Or.inr ⟨z,Or.inl rfl,hr⟩)

theorem certified_mono_depth {h a b:ℕ} (hab:a≤b) {z:ℂ}
    (hz:CertifiedDepth h a z) : CertifiedDepth h b z := by
  rcases hz with ⟨c,hc,N,hN,hr,he⟩|⟨c,hc,N,hN,hr,he⟩|hr
  · exact Or.inl ⟨c,hc,N,hN.trans hab,hr,he⟩
  · exact Or.inr (Or.inl ⟨c,hc,N,hN.trans hab,hr,he⟩)
  · exact Or.inr (Or.inr hr)

def Covered (arcs:List AlgebraicArcs.Arc) (z:ℂ) : Prop :=
  ∃arc∈arcs,z∈trace arc

/-- A single realized right separator, with the very same exterior and global
arc lists bound simultaneously to counts, degrees, exclusions, optional
per-point certificate data, and every reflected/reciprocal frontier point. -/
def HasBarrierFamily (h:ℤ) (E G:ℕ) (extra:ℂ→Prop) : Prop :=
  ∃u : Set ℂ, IsOpen u ∧ Disjoint (frontier u) (coreClosure h) ∧
    u⊆{z:ℂ | 1<z.re} ∧ (∃z∈coreClosure h,z∈u) ∧
    ∃outer whole : List AlgebraicArcs.Arc, outer.length≤E ∧ whole.length≤G ∧
      (∀a∈outer,HasDegree a 2) ∧ (∀a∈whole,HasDegree a 4) ∧
      (∀a∈outer,∀z∈trace a,z∉coreClosure h ∧ extra z) ∧
      (∀a∈whole,∀z∈trace a,z∉coreClosure h ∧ extra z) ∧
      (∀z∈frontier u,Covered outer z ∧ Covered outer (-z) ∧
        Covered whole z ∧ Covered whole (-z) ∧ Covered whole z⁻¹ ∧ Covered whole (-(z⁻¹)))

theorem family_mono_counts {h:ℤ} {E G E' G':ℕ} {extra:ℂ→Prop}
    (he:E≤E') (hg:G≤G') (hf:HasBarrierFamily h E G extra) : HasBarrierFamily h E' G' extra := by
  obtain ⟨u,hu,hf,hr,hw,outer,whole,hE,hG,hdE,hdG,heE,heG,hc⟩ := hf
  exact ⟨u,hu,hf,hr,hw,outer,whole,hE.trans he,hG.trans hg,hdE,hdG,heE,heG,hc⟩

end ArithmeticTopology.BarrierFamilies
