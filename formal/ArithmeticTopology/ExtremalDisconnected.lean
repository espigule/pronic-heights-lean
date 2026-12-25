import ArithmeticTopology.IntegerActivationPlateau
import ArithmeticTopology.WholePlaneGeometry

/-! The isolated extremal double zero is an actual singleton component. -/
noncomputable section
open Set
namespace ArithmeticTopology.ExtremalDisconnected
open DoubleZeroPersistence SquareEndpointDoubleZeros IntegerActivationPlateau

private theorem preconnected_subset_singleton {s: Set ℝ} {a:ℝ}
    (ha:IsLeast s a) (hiso:∃ε:ℝ,0<ε ∧ ∀r∈s,|r-a|<ε → r=a)
    {C:Set ℝ} (hC:IsPreconnected C) (hCa:a∈C) (hCs:C⊆s) : C⊆{a} := by
  intro y hy
  have hya:a≤y := ha.2 (hCs hy)
  by_contra hn
  have hne:y≠a := by simpa only [mem_singleton_iff] using hn
  have hlt:a<y := lt_of_le_of_ne hya hne.symm
  obtain ⟨ε,hε,he⟩ := hiso
  let δ:ℝ:=min ε (y-a)/2
  have hδ:0<δ := div_pos (lt_min hε (by linarith)) (by norm_num)
  have hδε:δ<ε := by dsimp [δ]; have hh:=min_le_left ε (y-a); linarith
  have hδy:δ≤y-a := by dsimp [δ]; have hh:=min_le_right ε (y-a); linarith
  have hb:a+δ∈C := hC.Icc_subset hCa hy ⟨by linarith,by linarith⟩
  have heq:=he (a+δ) (hCs hb) (by rw [add_sub_cancel_left,abs_of_pos hδ]; exact hδε)
  linarith

theorem endpoint_component_singleton {q:ℕ} (hq:3≤q) :
    connectedComponentIn (doubleZeroParameters (q^2)) (((q:ℝ)+1)⁻¹)={((q:ℝ)+1)⁻¹} := by
  have ha:=least_double_zero hq (h:=q^2) le_rfl (by nlinarith)
  apply Subset.antisymm
  · exact preconnected_subset_singleton ha (endpoint_isolated hq)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn ha.1)
      (connectedComponentIn_subset _ _)
  · exact singleton_subset_iff.mpr (mem_connectedComponentIn ha.1)

theorem double_zero_set_disconnected {q:ℕ} (hq:3≤q) :
    ¬IsPreconnected (doubleZeroParameters (q^2)) := by
  intro hc
  have hh:1≤q^2 := by nlinarith
  have hqR:(3:ℝ)≤q := by exact_mod_cast hq
  have hcore:(2:ℂ)∈coreClosure ((q^2:ℕ):ℤ) := by
    apply interior_subset (s:=coreClosure ((q^2:ℕ):ℤ))
    apply WholePlaneGeometry.annulus_mem_interior_core hh
    · norm_num
      have hpos:0<(q:ℝ)^2+1 := by positivity
      have hi:((q:ℝ)^2+1)⁻¹≤1 := inv_le_one_of_one_le₀ (by nlinarith)
      nlinarith
    · norm_num
      nlinarith
  have ho:(1/2:ℝ)∈doubleZeroParameters (q^2) :=
    active_subset_double_zero hh ⟨by norm_num,by norm_num,by simpa using hcore⟩
  have ha:=least_double_zero hq (h:=q^2) le_rfl (by nlinarith)
  have hsingle:=preconnected_subset_singleton ha (endpoint_isolated hq) hc ha.1 (Subset.refl _)
  have he:(1/2:ℝ)=((q:ℝ)+1)⁻¹ := hsingle ho
  have hb:=SquareEndpointWitnesses.center_bounds hq
  change 0<((q:ℝ)+1)⁻¹ ∧ ((q:ℝ)+1)⁻¹≤1/4 at hb
  linarith

end ArithmeticTopology.ExtremalDisconnected
#print axioms ArithmeticTopology.ExtremalDisconnected.endpoint_component_singleton
#print axioms ArithmeticTopology.ExtremalDisconnected.double_zero_set_disconnected
