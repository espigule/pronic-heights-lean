import ArithmeticTopology.HeightSixGridReflection

/-! A finite source table and its central reflection determine a concrete
compact control set.  This interface never substitutes a larger target set
for the checked source table. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixGridSet
open HeightSixGridReflection HeightSixJetPerturbation HeightSixBufferedControl

structure Row where
  col : ℤ
  lo : ℤ
  hi : ℤ
  deriving DecidableEq

def rowSet (N : ℝ) (r : Row) : Set (ℝ × ℝ) :=
  Icc ((r.col : ℝ)/N, (r.lo : ℝ)/N)
    (((r.col : ℝ)+1)/N, ((r.hi : ℝ)+1)/N)

def sourceSet {n : ℕ} (N : ℝ) (rows : Fin n → Row) : Set (ℝ × ℝ) :=
  ⋃ i, rowSet N (rows i)

def controlSet {n : ℕ} (N : ℝ) (rows : Fin n → Row) : Set (ℝ × ℝ) :=
  sourceSet N rows ∪ HeightSixGridReflection.flip '' sourceSet N rows

theorem rowSet_compact (N : ℝ) (r : Row) : IsCompact (rowSet N r) := isCompact_Icc

theorem sourceSet_compact {n : ℕ} (N : ℝ) (rows : Fin n → Row) :
    IsCompact (sourceSet N rows) := isCompact_iUnion (fun i => rowSet_compact N (rows i))

theorem controlSet_compact {n : ℕ} (N : ℝ) (rows : Fin n → Row) :
    IsCompact (controlSet N rows) :=
  (sourceSet_compact N rows).union ((sourceSet_compact N rows).image (by
    unfold HeightSixGridReflection.flip
    fun_prop))

theorem controlSet_symmetric {n : ℕ} (N : ℝ) (rows : Fin n → Row) (s : ℝ × ℝ) :
    s ∈ controlSet N rows ↔ HeightSixGridReflection.flip s ∈ controlSet N rows := by
  constructor
  · rintro (hs | ⟨t,ht,hst⟩)
    · exact Or.inr ⟨s,hs,rfl⟩
    · exact Or.inl (by simpa [←hst] using ht)
  · rintro (hs | ⟨t,ht,hst⟩)
    · exact Or.inr ⟨HeightSixGridReflection.flip s,hs,by simp⟩
    · exact Or.inl (by
      have h : t = s := by simpa using congrArg HeightSixGridReflection.flip hst
      exact h ▸ ht)

/-- Source rectangles satisfy the actual backward-control prefix box; the
reflected table satisfies it automatically. -/
theorem controlSet_box {n : ℕ} {N : ℝ} {rows : Fin n → Row}
    (hb : ∀ i, -4 ≤ ((rows i).col : ℝ)/N ∧ (((rows i).col : ℝ)+1)/N ≤ 4 ∧
      -3 ≤ ((rows i).lo : ℝ)/N ∧ (((rows i).hi : ℝ)+1)/N ≤ 3) :
    ∀ s ∈ controlSet N rows, Box s := by
  have hsource : ∀ s ∈ sourceSet N rows, Box s := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    rcases hi with ⟨⟨hpL,hvL⟩,⟨hpR,hvR⟩⟩
    rcases hb i with ⟨h1,h2,h3,h4⟩
    exact ⟨abs_le.mpr ⟨h1.trans hpL,hpR.trans h2⟩,
      abs_le.mpr ⟨h3.trans hvL,hvR.trans h4⟩⟩
  intro s hs
  rcases hs with hs | ⟨t,ht,rfl⟩
  · exact hsource s hs
  · simpa [Box,HeightSixGridReflection.flip] using hsource t ht

/-- Every checked source-row return and its reflected digit preserve the
same concrete finite control set and the same closed buffer. -/
theorem controlSet_return {n : ℕ} {N x η : ℝ} {rows : Fin n → Row}
    (hrows : ∀ i, ∀ s ∈ rowSet N (rows i), ∃ d : ℤ, |d| ≤ 6 ∧
      ∀ t : ℝ × ℝ, close η t (InvariantOrbits.realStep x (d : ℝ) s) →
        t ∈ controlSet N rows) :
    ∀ s ∈ controlSet N rows, ∃ d : ℤ, |d| ≤ 6 ∧
      ∀ t : ℝ × ℝ, close η t (InvariantOrbits.realStep x (d : ℝ) s) →
        t ∈ controlSet N rows := by
  have hsource : ∀ s ∈ sourceSet N rows, ∃ d : ℤ, |d| ≤ 6 ∧
      ∀ t : ℝ × ℝ, close η t (InvariantOrbits.realStep x (d : ℝ) s) →
        t ∈ controlSet N rows := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp hs
    exact hrows i s hi
  intro s hs
  rcases hs with hs | ⟨u,hu,rfl⟩
  · exact hsource s hs
  · obtain ⟨d,hd,hret⟩ := hsource u hu
    refine ⟨-d,by simpa using hd,?_⟩
    intro t ht
    apply (controlSet_symmetric N rows t).mpr
    apply hret (HeightSixGridReflection.flip t)
    rw [realStep_flip] at ht
    have hh := close_flip.mpr ht
    simpa using hh

/-- A source-bound finite reflected row certificate implies the literal
complex strip width.  Row inclusion, return, and entry hypotheses all refer
to the very same finite table. -/
theorem interior_of_reflected_rows {n : ℕ} {N : ℝ} (hN : 0 < N) (hNmax : N ≤ 21700)
    (rows : Fin n → Row) {c : ℂ}
    (hl : (137 : ℝ)/50 ≤ c.re) (hr : c.re ≤ (2999 : ℝ)/1000)
    (hy : |c.im| ≤ (1 : ℝ)/1000000)
    (hb : ∀ i, -4 ≤ ((rows i).col : ℝ)/N ∧ (((rows i).col : ℝ)+1)/N ≤ 4 ∧
      -3 ≤ ((rows i).lo : ℝ)/N ∧ (((rows i).hi : ℝ)+1)/N ≤ 3)
    (hrows : ∀ i, ∀ s ∈ rowSet N (rows i), ∃ d : ℤ, |d| ≤ 6 ∧
      ∀ t : ℝ × ℝ, close (1/N) t (InvariantOrbits.realStep c.re (d : ℝ) s) →
        t ∈ controlSet N rows)
    (ds : List ℤ) (hd : ∀ d ∈ ds, |d| ≤ 6) (hlen : ds.length ≤ 11)
    (he : ∀ t : ℝ × ℝ, close (1/N) t
      (InvariantOrbits.run (fun d : ℤ => InvariantOrbits.realStep c.re (d : ℝ)) ds (1,1)) →
        t ∈ controlSet N rows) : c ∈ interior (coreClosure 6) := by
  apply interior_of_buffered_certificate hl hr hy (controlSet N rows)
    (controlSet_compact N rows) (controlSet_box hb)
    (one_div_le_one_div_of_le hN hNmax) ?_ ds hd hlen ?_
  · intro s hs
    obtain ⟨d,hd',hr'⟩ := controlSet_return hrows s hs
    exact ⟨d,hd',fun t hp hv => hr' t ⟨hp,hv⟩⟩
  · exact fun t hp hv => he t ⟨hp,hv⟩

end ArithmeticTopology.HeightSixGridSet
#print axioms ArithmeticTopology.HeightSixGridSet.rowSet_compact
#print axioms ArithmeticTopology.HeightSixGridSet.sourceSet_compact
#print axioms ArithmeticTopology.HeightSixGridSet.controlSet_compact
#print axioms ArithmeticTopology.HeightSixGridSet.controlSet_symmetric
#print axioms ArithmeticTopology.HeightSixGridSet.controlSet_box
#print axioms ArithmeticTopology.HeightSixGridSet.controlSet_return
#print axioms ArithmeticTopology.HeightSixGridSet.interior_of_reflected_rows
