import ArithmeticTopology.HeightSixGridMap

/-! Target references are bounded indices into the source table (possibly
reflected). Thus the arithmetic checker cannot use an unrelated target row. -/
noncomputable section
open Set
namespace ArithmeticTopology.HeightSixGridTargets
open HeightSixGridSet HeightSixGridReflection HeightSixGridGeometry HeightSixGridMap
open HeightSixJetPerturbation

def reflectedRow (r : Row) : Row := ⟨-r.col-1,-r.hi-1,-r.lo-1⟩

structure Target (n : ℕ) where
  index : Fin n
  reflected : Bool

def targetRow {n : ℕ} (rows : Fin n → Row) (t : Target n) : Row :=
  if t.reflected then reflectedRow (rows t.index) else rows t.index

theorem rowSet_scaled {N : ℝ} (hN : 0 < N) (r : Row) (s : ℝ × ℝ) :
    s ∈ rowSet N r ↔
      (r.col : ℝ) ≤ N*s.1 ∧ N*s.1 ≤ (r.col : ℝ)+1 ∧
      (r.lo : ℝ) ≤ N*s.2 ∧ N*s.2 ≤ (r.hi : ℝ)+1 := by
  constructor
  · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
    have h1' := (div_le_iff₀ hN).mp h1
    have h2' := (div_le_iff₀ hN).mp h2
    have h3' := (le_div_iff₀ hN).mp h3
    have h4' := (le_div_iff₀ hN).mp h4
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩
  · rintro ⟨h1,h2,h3,h4⟩
    constructor <;> constructor
    · exact (div_le_iff₀ hN).mpr (by nlinarith)
    · exact (div_le_iff₀ hN).mpr (by nlinarith)
    · exact (le_div_iff₀ hN).mpr (by nlinarith)
    · exact (le_div_iff₀ hN).mpr (by nlinarith)

theorem reflected_mem {N : ℝ} (hN : 0 < N) (r : Row) (s : ℝ × ℝ) :
    s ∈ rowSet N (reflectedRow r) ↔ HeightSixGridReflection.flip s ∈ rowSet N r := by
  rw [rowSet_scaled hN, rowSet_scaled hN]
  simp only [reflectedRow,Int.cast_sub,Int.cast_neg,Int.cast_one,HeightSixGridReflection.flip]
  constructor <;> rintro ⟨h1,h2,h3,h4⟩ <;>
    exact ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith⟩

/-- Each bounded target reference denotes a subset of the exact finite
source control set used by the interior theorem. -/
theorem target_subset_control {n : ℕ} {N : ℝ} (hN : 0 < N) (rows : Fin n → Row)
    (t : Target n) : rowSet N (targetRow rows t) ⊆ controlSet N rows := by
  intro s hs
  cases h : t.reflected with
  | false =>
    simp only [targetRow,h,Bool.false_eq_true,ite_false] at hs
    exact Or.inl (mem_iUnion.mpr ⟨t.index,hs⟩)
  | true =>
    simp only [targetRow,h,ite_true] at hs
    have hm := (reflected_mem hN (rows t.index) s).mp hs
    exact Or.inr ⟨HeightSixGridReflection.flip s,mem_iUnion.mpr ⟨t.index,hm⟩,by simp⟩

/-- Exact endpoint bounds and a consecutive-column chain of actual source
row references imply a buffered return into that same control set. -/
theorem buffered_return_to_source {n k : ℕ} {a b Q N m : ℤ}
    (hQ : 0 < Q) (hN : 0 < N) {x : ℝ}
    (hx : 0 ≤ x) (ha : (a : ℝ) ≤ x*Q) (hb : x*Q ≤ b)
    (rows : Fin n → Row) (r : Row) (d PL PH VL VH : ℤ)
    (bounds : ImageBounds a b Q N m r d PL PH VL VH)
    (targets : Fin (k+1) → Target n)
    (hcols : ∀ i, (targetRow rows (targets i)).col = PL + (i.val : ℤ))
    (hend : PH = PL + (k : ℤ))
    (hvertical : ∀ i, (targetRow rows (targets i)).lo ≤ VL ∧
      VH ≤ (targetRow rows (targets i)).hi)
    (s : ℝ × ℝ) (hs : s ∈ rowSet (N : ℝ) r)
    (t : ℝ × ℝ)
    (ht : close ((m : ℝ)/N) t (InvariantOrbits.realStep x (d : ℝ) s)) :
    t ∈ controlSet (N : ℝ) rows := by
  have hNr : (0 : ℝ)<N := by exact_mod_cast hN
  obtain ⟨hpL,hpR,hvL,hvR⟩ := image_bounds_sound hQ hN hx ha hb r d PL PH VL VH
    bounds s hs t ht
  have hendR : (PH : ℝ)=(PL : ℝ)+(k : ℝ) := by exact_mod_cast hend
  obtain ⟨i,hi,hiL,hiR⟩ := unit_columns_cover k (b := (PL : ℝ)) hpL (by linarith)
  let fi : Fin (k+1) := ⟨i,by omega⟩
  apply target_subset_control hNr rows (targets fi)
  rw [rowSet_scaled hNr]
  have hcol : ((targetRow rows (targets fi)).col : ℝ)=(PL : ℝ)+(i : ℝ) := by
    exact_mod_cast hcols fi
  have hlo : ((targetRow rows (targets fi)).lo : ℝ)≤(VL : ℝ) := by
    exact_mod_cast (hvertical fi).1
  have hhi : (VH : ℝ)≤((targetRow rows (targets fi)).hi : ℝ) := by
    exact_mod_cast (hvertical fi).2
  exact ⟨by linarith,by linarith,hlo.trans hvL,by linarith⟩

end ArithmeticTopology.HeightSixGridTargets
#print axioms ArithmeticTopology.HeightSixGridTargets.rowSet_scaled
#print axioms ArithmeticTopology.HeightSixGridTargets.reflected_mem
#print axioms ArithmeticTopology.HeightSixGridTargets.target_subset_control
#print axioms ArithmeticTopology.HeightSixGridTargets.buffered_return_to_source
